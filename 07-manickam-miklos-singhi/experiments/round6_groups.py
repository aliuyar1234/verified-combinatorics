"""Search and kernel-check grouped MMS certificates for odd sizes 33 through 39."""

import argparse
from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
import json
from pathlib import Path
import sqlite3
from math import comb, lcm

import highspy
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix

from round6_parallel import key_for, parallel_groups
from round6_regions import check_modules, replace_text
from round6_small import integer_dual, run_model

ROOT = Path(__file__).resolve().parent.parent


@dataclass(frozen=True)
class Design:
    n: int
    singles: int
    types: tuple[tuple[int, int, int], ...]
    goal: int

    @property
    def pairs(self):
        return (self.n - self.singles) // 2

    @property
    def digits(self):
        largest = max(
            comb(self.pairs, p) * comb(self.singles, s) for p, s, _ in self.types
        )
        return (largest + 1).bit_length()

    @property
    def work_prefix(self):
        charges = "-".join(str(w) for _, _, w in self.types)
        return (
            ROOT / "experiments" / "target" / f"group-{self.n}-{self.singles}-{charges}"
        )

    def edges(self):
        return [
            (x, y)
            for p, s, _ in self.types
            for x in combinations(range(self.pairs), p)
            for y in combinations(range(self.singles), s)
        ]


DESIGNS = {
    39: Design(39, 7, ((4, 0, 33), (3, 2, 13)), 43680),
    37: Design(37, 9, ((4, 0, 576), (3, 2, 121), (2, 4, 44)), 576576),
    35: Design(35, 9, ((4, 0, 2646), (3, 2, 525), (2, 4, 220)), 2162160),
    33: Design(33, 9, ((4, 0, 84), (3, 2, 21), (2, 4, 8)), 66528),
}


def strict_cone(matrix, bounds, negative_count):
    """Return a feasible search direction or a dual checked in exact integer arithmetic."""
    costs = np.ones(matrix.shape[1])
    attempts = (
        ("highs", {}),
        ("highs-ds", {"presolve": False}),
        ("highs-ipm", {"presolve": False}),
        (
            "highs-ds",
            {"primal_feasibility_tolerance": 1e-9, "dual_feasibility_tolerance": 1e-9},
        ),
    )
    last = None
    tried_dual = False
    for method, options in attempts:
        result = linprog(
            costs, A_ub=matrix, b_ub=bounds, method=method, options=options
        )
        if result.success:
            return result.x, None
        last = result.message
        if not tried_dual:
            tried_dual = True
            try:
                return None, integer_dual(matrix, negative_count)
            except ArithmeticError:
                # An inconclusive primal status also occurs for very narrow
                # feasible cones. Retry with a different algorithm or presolve.
                pass
    raise RuntimeError(f"the grouped sign cone could not be classified: {last}")


def pivot_minimizer(matrix, warm):
    """Minimize a candidate edge on the same normalized cone for every pivot trial."""
    rows, variables = matrix.shape
    if not warm:

        def separate(cost):
            result = linprog(
                cost,
                A_ub=matrix,
                b_ub=np.zeros(rows),
                A_eq=np.ones((1, variables)),
                b_eq=[1],
                method="highs",
            )
            if not result.success:
                raise RuntimeError(result.message)
            return result.fun, result.x

        return separate

    solver = highspy.Highs()
    solver.setOptionValue("output_flag", False)
    solver.setOptionValue("threads", 1)
    solver.setOptionValue("presolve", "off")
    solver.addCols(
        variables,
        np.zeros(variables),
        np.zeros(variables),
        np.full(variables, np.inf),
        0,
        [],
        [],
        [],
    )
    sparse = csr_matrix(np.vstack((matrix, np.ones(variables))))
    solver.addRows(
        rows + 1,
        np.r_[np.full(rows, -np.inf), 1],
        np.r_[np.zeros(rows), 1],
        sparse.nnz,
        sparse.indptr,
        sparse.indices,
        sparse.data,
    )
    columns = np.arange(variables, dtype=np.int32)

    def optimize(cost):
        solver.changeColsCost(variables, columns, cost)
        if run_model(solver) != highspy.HighsModelStatus.kOptimal:
            raise RuntimeError("the homogeneous pivot cone has no normalized solution")
        return solver.getObjectiveValue(), np.asarray(solver.getSolution().col_value)

    return optimize


class GroupSearch:
    def __init__(self, design, *, warm_pivots=False):
        self.design = design
        self.warm_pivots = warm_pivots
        m, s = design.pairs, design.singles
        self.goal = design.goal
        self.charges = [w for _, _, w in design.types]
        self.edges = design.edges()
        self.nodes = 0
        indices = {e: i for i, e in enumerate(self.edges)}
        self.starts = [0]
        class_ids = {}
        for h, (p, j, _) in enumerate(design.types):
            class_ids[p, j] = h
            self.starts.append(self.starts[-1] + comb(m, p) * comb(s, j))
        self.parents, self.down, self.up, self.kind = [], [], [], []
        gaps = []
        for i, (x, y) in enumerate(self.edges):
            kind = class_ids[len(x), len(y)]
            self.kind.append(kind)
            parents = []
            for axis, cols in enumerate((x, y)):
                for j, v in enumerate(cols):
                    if v > (cols[j - 1] + 1 if j else 0):
                        smaller = cols[:j] + (v - 1,) + cols[j + 1 :]
                        parents.append(indices[(x, smaller) if axis else (smaller, y)])
            self.parents.append(parents)
            self.up.append(1 << (i - self.starts[kind]))
            mask = self.up[-1]
            for j in parents:
                mask |= self.down[j]
            self.down.append(mask)
            diff = s * len(x) - m * len(y)
            gaps.append(
                [m * sum(v < j for v in x) - len(x) * j for j in range(1, m)]
                + [s * sum(v < j for v in y) - len(y) * j for j in range(1, s)]
                + [len(x) + len(y), diff, -diff]
            )
        for i in reversed(range(len(self.edges))):
            for j in self.parents[i]:
                self.up[j] |= self.up[i]
        self.matrix = np.asarray(gaps, dtype=np.int64)

        self.initial_counts = []
        self.coordinates = []
        self.rank_terms = []
        for h, (p, j, _) in enumerate(design.types):
            start, end = self.starts[h : h + 2]
            self.initial_counts.append(
                np.array([d.bit_count() for d in self.down[start:end]], dtype=np.int32)
            )
            coordinates = []
            terms = []
            for axis, width, length, stride in ((0, m, p, comb(s, j)), (1, s, j, 1)):
                coordinates.append(
                    np.asarray(
                        [edge[axis] for edge in self.edges[start:end]], dtype=np.int16
                    )
                )
                terms.append(
                    [
                        np.asarray(
                            [
                                stride * comb(width - v - 1, length - c)
                                for v in range(width)
                            ],
                            dtype=np.int32,
                        )
                        for c in range(length)
                    ]
                )
            self.coordinates.append(coordinates)
            self.rank_terms.append(terms)
        self.initial_counts = tuple(self.initial_counts)
        self.parent_indices = np.full(
            (len(self.edges), max(map(len, self.parents))),
            len(self.edges),
            dtype=np.int32,
        )
        for i, parents in enumerate(self.parents):
            self.parent_indices[i, : len(parents)] = parents
        self.meet_indices = lru_cache(maxsize=128)(self._meet_indices)
        self.uncovered = lru_cache(maxsize=64)(self._uncovered)

    def _meet_indices(self, pivot):
        """Rank the coordinatewise minimum of each box in its own product of two lattices."""
        kind = self.kind[pivot]
        count = self.starts[kind + 1] - self.starts[kind]
        rank = np.full(count, count - 1, dtype=np.int32)
        for axis, terms in enumerate(self.rank_terms[kind]):
            for j, term in enumerate(terms):
                clipped = np.minimum(
                    self.coordinates[kind][axis][:, j], self.edges[pivot][axis][j]
                )
                rank -= term[clipped]
        return rank

    def _uncovered(self, pos):
        """Return the counts outside the positive boxes and the known weighted total."""
        if not pos:
            return self.initial_counts, 0
        earlier, known = self.uncovered(pos[:-1])
        pivot = pos[-1]
        kind = self.kind[pivot]
        counts = earlier[kind]
        gain = int(counts[pivot - self.starts[kind]])
        # D(x) intersect D(pivot) is D(min(x,pivot)); subtract the old
        # uncovered count of that intersection before adding the new pivot.
        after = list(earlier)
        after[kind] = counts - counts[self.meet_indices(pivot)]
        return tuple(after), known + self.charges[kind] * gain

    def search(self, positive=(), negative=()):
        # Persist branch decisions and exact leaves individually. An interrupted
        # run can replay the completed regions before continuing the same tree.
        with sqlite3.connect(
            self.design.work_prefix.with_suffix(".sqlite"), timeout=120
        ) as db:
            db.execute("pragma journal_mode=WAL")
            db.execute(
                "create table if not exists nodes (key blob primary key, result text not null)"
            )
            db.commit()

            def visit(pos, neg, masks):
                self.nodes += 1
                key = key_for(pos, neg)
                row = db.execute(
                    "select result from nodes where key=?", (key,)
                ).fetchone()
                if row is None:
                    node = self.branch(pos, neg, masks)
                    inserted = db.execute(
                        "insert or ignore into nodes values (?,?)",
                        (key, json.dumps(node)),
                    )
                    db.commit()
                    if not inserted.rowcount:
                        row = db.execute(
                            "select result from nodes where key=?", (key,)
                        ).fetchone()
                        node = json.loads(row[0])
                else:
                    node = json.loads(row[0])
                if node[0] == "leaf":
                    return node
                candidate = node[1]
                right = visit(pos, neg + (candidate,), masks)
                kind = self.kind[candidate]
                next_masks = list(masks)
                next_masks[kind] |= self.down[candidate]
                left = visit(pos + (candidate,), neg, tuple(next_masks))
                return ("split", candidate, left, right)

            return visit(
                tuple(positive), tuple(negative), self.positive_masks(positive)
            )

    def positive_masks(self, pos):
        masks = [0] * len(self.charges)
        for i in pos:
            masks[self.kind[i]] |= self.down[i]
        return tuple(masks)

    def validate(self, tree):
        """Check each proposed leaf using integer counts and exact gap coefficients."""
        stack = [(tree, frozenset(), frozenset(), (0,) * len(self.charges))]
        nodes = leaves = rows = 0
        while stack:
            node, pos, neg, masks = stack.pop()
            nodes += 1
            if node[0] == "split":
                _, pivot, left, right = node
                if not 0 <= pivot < len(self.edges):
                    raise ValueError("split pivot outside the grouped family")
                kind = self.kind[pivot]
                after = list(masks)
                after[kind] |= self.down[pivot]
                stack.append((right, pos, neg | {pivot}, masks))
                stack.append((left, pos | {pivot}, neg, tuple(after)))
                continue
            if node[0] != "leaf":
                raise ValueError(f"unexpected group certificate tag {node[0]}")
            _, ns, ps = node
            leaves += 1
            rows += len(ns) + len(ps)
            if not ns or not any(w > 0 for _, w in ns):
                raise ValueError("a leaf needs a strict negative row")
            if any(
                not 0 <= i < len(self.edges) or not isinstance(w, int) or w < 0
                for i, w in ns + ps
            ):
                raise ValueError("invalid row index or integer multiplier")
            if any(i not in pos for i, _ in ps):
                raise ValueError("positive row outside the current assumptions")
            known = sum(w * m.bit_count() for w, m in zip(self.charges, masks))
            for i, _ in ns:
                if i in neg:
                    continue
                h = self.kind[i]
                union_size = (
                    known + self.charges[h] * (self.down[i] & ~masks[h]).bit_count()
                )
                if union_size < self.goal:
                    raise ValueError("the negative row is not forced by the count")
            net = np.zeros(self.matrix.shape[1], dtype=object)
            for i, w in ns:
                net += self.matrix[i].astype(object) * w
            for i, w in ps:
                net -= self.matrix[i].astype(object) * w
            if any(v < 0 for v in net):
                raise ValueError(
                    "the proposed dual fails an exact coefficient inequality"
                )
        return nodes, leaves, rows

    def branch(self, pos, neg, masks):
        uncovered, known = self.uncovered(pos)
        total_charge = sum(
            w * (end - start)
            for w, start, end in zip(self.charges, self.starts, self.starts[1:])
        )
        # Rational layer mixtures can have an arbitrarily large common denominator.
        score_type = np.int64 if total_charge <= np.iinfo(np.int64).max else object
        sizes = np.concatenate(
            [
                known + w * counts.astype(score_type)
                for w, counts in zip(self.charges, uncovered)
            ]
        )
        forced = sizes >= self.goal
        padded = np.r_[forced, False]
        minimal = np.flatnonzero(forced & ~padded[self.parent_indices].any(axis=1))
        rows = sorted(set(minimal) | set(neg))
        matrix = np.vstack((self.matrix[rows], -self.matrix[list(pos)]))
        rhs = np.r_[-np.ones(len(rows)), np.zeros(len(pos))]
        point, dual = strict_cone(matrix, rhs, len(rows))
        if dual is not None:
            return (
                "leaf",
                [(int(i), v) for i, v in zip(rows, dual) if v],
                [(int(i), v) for i, v in zip(pos, dual[len(rows) :]) if v],
            )
        sums = self.matrix @ point
        good = sum(
            w * int(np.count_nonzero(sums[start:end] >= -1e-7))
            for w, start, end in zip(self.charges, self.starts, self.starts[1:])
        )
        if good < self.goal:
            ratios = [Fraction(v).limit_denominator(10**7) for v in point]
            scale = lcm(*(v.denominator for v in ratios))
            exact = [int(scale * v) for v in ratios]
            if min(exact) >= 0:
                values = self.matrix.astype(object) @ np.array(exact, dtype=object)
                score = sum(
                    w * int(np.count_nonzero(values[start:end] >= 0))
                    for w, start, end in zip(self.charges, self.starts, self.starts[1:])
                )
                if score < self.goal:
                    raise ValueError(
                        f"group design counterexample with score {score} < {self.goal}: {exact}"
                    )
        options = np.flatnonzero(
            (sums >= -1e-7) & (sizes > known) & (sizes < self.goal)
        )
        options = options[np.argsort(-sizes[options], kind="stable")]
        if not len(options):
            raise RuntimeError("no advancing pivot in the current feasible cone")
        candidate = int(options[0])
        possible = np.ones(len(options), dtype=bool)
        minimize = pivot_minimizer(matrix, self.warm_pivots)
        for j, i in enumerate(options):
            if not possible[j]:
                continue
            minimum, witness = minimize(self.matrix[i])
            if minimum >= -1e-8:
                candidate = int(i)
                break
            possible &= self.matrix[options] @ witness >= -1e-8
        if (int(sizes[candidate]) - known) * 25 < self.goal - known:
            unknown = []
            for h, (start, end) in enumerate(zip(self.starts, self.starts[1:])):
                unavailable = (
                    int.from_bytes(
                        np.packbits(forced[start:end], bitorder="little").tobytes(),
                        "little",
                    )
                    | masks[h]
                )
                for i in neg:
                    if self.kind[i] == h:
                        unavailable |= self.up[i]
                unknown.append(((1 << (end - start)) - 1) ^ unavailable)

            def gain(i):
                kind = self.kind[i]
                return min(
                    sizes[i] - known,
                    self.charges[kind] * (self.up[i] & unknown[kind]).bit_count(),
                )

            candidate = int(max(options, key=gain))
        return ("split", candidate)


def write_design(design):
    n = design.n
    raw = ",".join(f"⟨{p},{s},{w}⟩" for p, s, w in design.types)
    proof = " | ".join("rfl" for _ in design.types)
    text = f"""import MMSConjecture.GroupSchemeCertificate

namespace MMSConjecture.Grouped.N{n}
open MMSConjecture.GroupScheme

def scheme : Design := ⟨{design.pairs},{design.singles},{design.goal},{design.digits},[{raw}]⟩

theorem admissible : Admissible scheme := by
  constructor
  · decide
  · decide
  · decide
  · decide
  · decide
  · intro c hc
    simp only [scheme,List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with {proof} <;> decide
  · decide +kernel
  · decide
  · decide
  · decide
  · decide

end MMSConjecture.Grouped.N{n}
"""
    replace_text(ROOT / "lean" / "MMSConjecture" / f"GroupDesign{n}.lean", text)


def serialize(design, tree, *, records=None, limit=96):
    n, singles = design.n, design.singles
    pairs = design.pairs
    edges = design.edges()
    directory = ROOT / "lean" / "MMSConjecture" / "Certificates" / f"Groups{n}"
    contexts = {}

    def lst(items):
        return "[" + ",".join(map(str, items)) + "]"

    def write(t, pos, neg):
        number = len(contexts) + 1
        contexts[number] = (pos, neg)
        constants, deps = {}, []

        def named(i):
            if i not in constants:
                constants[i] = f"b{len(constants)}"
            return constants[i]

        def seq(items):
            return lst(named(i) for i in reversed(items))

        def term(subtree):
            if subtree[0] == "stored":
                deps.append(subtree[1])
                return ".stored"
            if subtree[0] == "split":
                _, i, left, right = subtree
                return f"(.split {named(i)} {term(left)}\n  {term(right)})"
            _, ns, ps = subtree

            def rows(rs):
                return lst(f"({(pairs + singles) * c},{named(i)})" for i, c in rs)

            def weight(rs):
                return sum(c * (len(edges[i][0]) + len(edges[i][1])) for i, c in rs)

            base = weight(ns) - weight(ps)
            if base < 0:
                raise ValueError("negative total-sum coefficient")
            return f"(.leaf {rows(ns)} {rows(ps)} {base})"

        cert = term(t)
        p, q = seq(pos), seq(neg)
        deps = list(dict.fromkeys(deps))
        saved = lst(f"({seq(contexts[i][0])},{seq(contexts[i][1])})" for i in deps)
        proof = "solved_nil"
        for i in reversed(deps):
            proof = f"(solved_cons region{i} {proof})"
        body = [f"import MMSConjecture.GroupDesign{n}"]
        body += [
            f"import MMSConjecture.Certificates.Groups{n}.Part{i:05}" for i in deps
        ]
        body += [
            "",
            f"namespace MMSConjecture.Grouped.N{n}",
            "open MMSConjecture.GroupScheme",
            "",
            "set_option Elab.async false",
            "set_option maxRecDepth 65536",
            "set_option maxHeartbeats 0",
            "",
        ]
        body += [
            f"private def {v} : Box {pairs} {singles} := ({lst(edges[i][0])},{lst(edges[i][1])})"
            for i, v in constants.items()
        ]
        body += [
            "",
            f"private def saved : List (Context scheme) := {saved}",
            f"private def cert : Certificate scheme :=\n  {cert}",
            "",
            f"theorem region{number} : Excludes scheme {p} {q} :=",
            f"  verify scheme admissible saved {proof} {p} {q} cert (by decide +kernel)",
            "",
            f"end MMSConjecture.Grouped.N{n}",
            "",
        ]
        replace_text(directory / f"Part{number:05}.lean", "\n".join(body))
        return ("stored", number), 0

    def visit(t, pos, neg):
        if t is None:
            row = records.get(key_for(pos, neg))
            if row is None:
                return None, 0
            t = json.loads(row)
        if t[0] == "split":
            pivot = t[1]
            # Database entries store the pivot; full JSON trees carry both
            # children. Publish the same right-first prefix in either form.
            right_tree = t[3] if len(t) == 4 else None
            left_tree = t[2] if len(t) == 4 else None
            right, rc = visit(right_tree, pos, neg + (pivot,))
            if right is None:
                return None, 0
            left, lc = visit(left_tree, pos + (pivot,), neg)
            if left is None:
                return None, 0
            branch, count = ("split", pivot, left, right), 1 + lc + rc
        else:
            branch, count = t, 1
        if count >= limit or not pos and not neg:
            return write(branch, pos, neg)
        return branch, count

    entry, _ = visit(tree, (), ())
    if entry is None:
        return len(contexts)
    number = entry[1]
    size = directory.parent.parent / f"Size{n}K8Design.lean"
    replace_text(
        size,
        f"import MMSConjecture.Certificates.Groups{n}.Part{number:05}\n\n"
        "namespace MMSConjecture\n\n"
        f"theorem size_{n}_8_design : MMSHolds {n} 8 := GroupScheme.proves Grouped.N{n}.scheme Grouped.N{n}.admissible Grouped.N{n}.region{number}\n\n"
        "end MMSConjecture\n",
    )
    return number


def write_prefix(design):
    """Publish the contiguous postorder prefix of an unfinished search."""
    final = ROOT / "lean" / "MMSConjecture" / f"Size{design.n}K8Design.lean"
    if final.is_file():
        raise ValueError(
            "the complete size module already exists; use --write-lean to regenerate its whole tree"
        )
    path = design.work_prefix.with_suffix(".sqlite")
    with sqlite3.connect(f"file:{path}?mode=ro", uri=True) as db:
        records = dict(db.execute("select key,result from nodes"))
    write_design(design)
    return serialize(design, None, records=records)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int, choices=sorted(DESIGNS))
    parser.add_argument("--write-lean", action="store_true")
    parser.add_argument(
        "--write-prefix",
        action="store_true",
        help="serialize closed modules from an unfinished grouped search",
    )
    parser.add_argument(
        "--warm-pivots",
        action="store_true",
        help="reuse the simplex basis between candidate tests",
    )
    parser.add_argument(
        "--check-jobs",
        type=int,
        metavar="N",
        help="check the modules already on disk in batches of N",
    )
    parser.add_argument(
        "--workers",
        type=int,
        default=1,
        help="explore disjoint sign branches on N local workers",
    )
    args = parser.parse_args()
    if args.workers < 1:
        parser.error("--workers must be positive")
    design = DESIGNS[args.n]
    folder = ROOT / "lean" / "MMSConjecture" / "Certificates" / f"Groups{design.n}"
    if args.write_prefix:
        print(f"Wrote {write_prefix(design)} closed proof modules for n={design.n}.")
    elif args.check_jobs is not None:
        check_modules(
            folder,
            f"MMSConjecture.Certificates.Groups{design.n}",
            f"Size{design.n}K8Design",
            args.check_jobs,
        )
    else:
        cache = design.work_prefix.with_suffix(".json")
        search = GroupSearch(design, warm_pivots=args.warm_pivots)
        if cache.exists():
            tree = json.loads(cache.read_text())
        else:
            if args.workers > 1:
                parallel_groups(design, args.workers, args.warm_pivots)
            tree = search.search()
            replace_text(cache, json.dumps(tree))
            print(f"Closed {search.nodes} sign-tree nodes at n={design.n}.")
        nodes, leaves, rows = search.validate(tree)
        print(
            f"Validated {nodes} nodes, {leaves} leaves and {rows} integer-weighted rows at n={design.n}."
        )
        if args.write_lean:
            write_design(design)
            print(
                f"Wrote {serialize(design, tree)} group proof modules for n={design.n}."
            )
