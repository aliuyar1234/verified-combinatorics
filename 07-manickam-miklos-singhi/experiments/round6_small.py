"""Search and replay exact MMS sign trees using HiGHS and a C++ dominance lattice.

Run with Python, NumPy, SciPy, highspy, and clang++. Searches resume from the
size-specific SQLite database under experiments/target. Use --write-lean to
serialize a completed tree; Lake checks the resulting module independently.
"""

import argparse
import ctypes as ct
from fractions import Fraction
import hashlib
import json
from math import comb, gcd, lcm
from pathlib import Path
import sqlite3
import subprocess
import tempfile
import sys

import highspy
import numpy as np
from scipy.optimize import linprog

from round6_render import render

HERE = Path(__file__).resolve().parent
TARGET = HERE / "target"
TARGET.mkdir(exist_ok=True)
SOURCE = HERE / "round6_lattice.cpp"
LIBRARY = TARGET / "round6_lattice.bin"
if not LIBRARY.exists() or LIBRARY.stat().st_mtime_ns < SOURCE.stat().st_mtime_ns:
    with tempfile.TemporaryDirectory(dir=TARGET) as scratch:
        built = Path(scratch) / LIBRARY.name
        subprocess.run(
            [
                "clang++",
                "-std=c++17",
                "-O3",
                "-shared",
                "-fPIC",
                str(SOURCE),
                "-o",
                str(built),
            ],
            check=True,
        )
        built.replace(LIBRARY)

lib = ct.CDLL(str(LIBRARY))
ptr = ct.POINTER(ct.c_int)
data = np.ctypeslib.ndpointer(dtype=np.int32, flags="C_CONTIGUOUS")
lib.lattice_new.argtypes = [ct.c_int, ct.c_int]
lib.lattice_new.restype = ct.c_void_p
lib.lattice_free.argtypes = [ct.c_void_p]
lib.lattice_front.argtypes = [ct.c_void_p, ct.c_int, data, ct.POINTER(ptr)]
lib.lattice_query.argtypes = [ct.c_void_p, ct.c_int, data, data, data]
lib.lattice_known.argtypes = [ct.c_void_p]
lib.lattice_separate.argtypes = [
    ct.c_void_p,
    np.ctypeslib.ndpointer(dtype=np.float64, flags="C_CONTIGUOUS"),
    ct.c_double,
    ct.c_int,
    data,
]


def run_model(solver):
    statuses = (highspy.HighsModelStatus.kOptimal, highspy.HighsModelStatus.kInfeasible)
    solver.run()
    status = solver.getModelStatus()
    if status in statuses:
        return status
    for algorithm in ("simplex", "ipm"):
        solver.clearSolver()
        solver.setOptionValue("presolve", "on")
        solver.setOptionValue("solver", algorithm)
        solver.run()
        status = solver.getModelStatus()
        if status in statuses:
            return status
    raise RuntimeError(f"HiGHS did not resolve the active model: {status}")


def integer_dual(matrix, negative_count):
    """Recover exact coefficients, including when the vertex has a large denominator."""
    normalization = [1] * negative_count + [0] * (len(matrix) - negative_count)

    def checked(rationals):
        scale = lcm(*(v.denominator for v in rationals))
        coeff = [int(v * scale) for v in rationals]
        if any(v < 0 for v in coeff) or not any(coeff[:negative_count]):
            return None
        if any(sum(int(a) * v for a, v in zip(col, coeff)) < 0 for col in matrix.T):
            return None
        common = gcd(*coeff)
        return [v // common for v in coeff]

    def recover(x, support):
        # Normalize the dual mass on strict rows to one. On a basic feasible
        # solution, tight coordinates supply the remaining independent equations.
        if not support:
            return None
        width = len(support)
        basis = {}
        normals = [normalization] + list(matrix.T[np.argsort(abs(matrix.T @ x))])
        for i, normal in enumerate(normals):
            row = [Fraction(int(normal[j])) for j in support] + [Fraction(i == 0)]
            for pivot in sorted(basis):
                if row[pivot]:
                    factor = row[pivot]
                    row = [a - factor * b for a, b in zip(row, basis[pivot])]
            pivot = next((j for j in range(width) if row[j]), None)
            if pivot is None:
                continue
            factor = row[pivot]
            basis[pivot] = [a / factor for a in row]
            if len(basis) == width:
                break
        if len(basis) < width:
            return None
        y = [Fraction(0)] * width
        for j in reversed(range(width)):
            row = basis[j]
            y[j] = row[-1] - sum(row[t] * y[t] for t in range(j + 1, width))
        rationals = [Fraction(0)] * len(x)
        for j, v in zip(support, y):
            rationals[j] = v
        return checked(rationals)

    for method, options in [
        ("highs", {}),
        (
            "highs-ds",
            {
                "presolve": False,
                "dual_feasibility_tolerance": 1e-9,
                "primal_feasibility_tolerance": 1e-9,
            },
        ),
        ("highs-ipm", {"presolve": False}),
    ]:
        result = linprog(
            np.ones(len(matrix)),
            A_ub=-matrix.T,
            b_ub=np.zeros(matrix.shape[1]),
            A_eq=[normalization],
            b_eq=[1],
            method=method,
            options=options,
        )
        if not result.success:
            continue
        cert = checked([Fraction(v).limit_denominator(10**7) for v in result.x])
        if cert is not None:
            return cert
        for tolerance in (1e-10, 0, 1e-8):
            cert = recover(result.x, np.flatnonzero(result.x > tolerance).tolist())
            if cert is not None:
                return cert
    raise ArithmeticError("no exact dual recovered from the active infeasible model")


class LatticeSearch:
    def weights(self, x):
        offsets = self.n * np.cumsum(np.r_[x[:-1], 0][::-1])[::-1]
        return offsets - np.arange(1, self.n) @ x[:-1] + x[-1]

    def sums(self, x, table):
        return self.weights(x)[table].sum(axis=1)

    def __init__(self, n, k, *, full_frontier=False):
        if not (2 <= k <= 8 and k <= n <= 39):
            raise ValueError("supported dimensions require 2 ≤ k ≤ 8 and k ≤ n ≤ 39")
        self.n, self.k = n, k
        self.full_frontier = full_frontier
        self.goal, self.size = comb(n - 1, k - 1), comb(n, k)
        self.context = lib.lattice_new(n, k)
        self.nodes = 0
        self.sets = self
        self.db = sqlite3.connect(TARGET / f"search-{n}-{k}.sqlite", timeout=120)
        self.db.execute(
            "create table if not exists nodes (key blob primary key, result text not null)"
        )

    def __getitem__(self, i):
        return self.query([i])[0][0].tolist()

    def query(self, ids):
        ids = np.asarray(ids, dtype=np.int32)
        sets = np.empty((len(ids), self.k), np.int32)
        sizes = np.empty(len(ids), np.int32)
        lib.lattice_query(self.context, len(ids), ids, sets, sizes)
        return sets, sizes

    def gaps(self, rows):
        ss = self.query(rows)[0]
        return np.column_stack(
            [self.n * (ss < j).sum(axis=1) - self.k * j for j in range(1, self.n)]
            + [np.full(len(ss), self.k)]
        )

    def close(self):
        self.db.commit()
        self.db.close()
        lib.lattice_free(self.context)

    def visit(self, pos=(), neg=()):
        self.nodes += 1
        key = hashlib.blake2b(
            np.asarray(pos + (-1,) + neg, np.int32).tobytes(), digest_size=20
        ).digest()
        cached = self.db.execute(
            "select result from nodes where key=?", (key,)
        ).fetchone()
        if cached:
            entry = json.loads(cached[0])
        else:
            entry = self.branch(pos, neg)
            cursor = self.db.execute(
                "insert or ignore into nodes values (?,?)", (key, json.dumps(entry))
            )
            if not cursor.rowcount:
                stored = self.db.execute(
                    "select result from nodes where key=?", (key,)
                ).fetchone()
                entry = json.loads(stored[0])
            if self.nodes % 20 == 0:
                self.db.commit()
        if entry[0] == "leaf":
            return entry
        candidate = entry[1]
        right = self.visit(pos, neg + (candidate,))
        left = self.visit(pos + (candidate,), neg)
        return ("split", candidate, left, right)

    def branch(self, pos, neg, *, all_rows=False, random_seed=None, progress=True):
        result = ptr()
        nr = lib.lattice_front(
            self.context, len(pos), np.asarray(pos, np.int32), ct.byref(result)
        )
        minimal = np.ctypeslib.as_array(result, shape=(nr,)).copy()
        # Start with a spread of frontier rows. In full-frontier mode, scan
        # the native coordinate table to add violated constraints on demand.
        use_full = self.k >= 8 and (all_rows or self.full_frontier)
        if len(minimal) > 1800 and (use_full or not all_rows):
            pick = np.linspace(0, len(minimal) - 1, 1500, dtype=int)
            minimal = np.unique(np.r_[minimal[:150], minimal[pick], minimal[-150:]])
        rows = sorted(set(minimal.tolist() + list(neg)))
        mat = self.gaps(rows)
        if pos:
            mat = np.vstack((mat, -self.gaps(list(pos))))
        rhs = [-1] * len(rows) + [0] * len(pos)
        solver = highspy.Highs()
        solver.setOptionValue("output_flag", False)
        solver.setOptionValue("threads", 1)
        solver.setOptionValue("presolve", "off")
        solver.addCols(
            self.n,
            np.ones(self.n),
            np.zeros(self.n),
            np.full(self.n, np.inf),
            0,
            [],
            [],
            [],
        )
        columns = np.arange(self.n, dtype=np.int32)
        active = []
        rhs = np.asarray(rhs, dtype=float)

        extra = {}
        separated = np.empty(12, dtype=np.int32)
        sampled = set(rows)

        def solve(bounds, *, separate=False):
            while True:
                status = run_model(solver)
                if status == highspy.HighsModelStatus.kInfeasible:
                    return status
                assert status == highspy.HighsModelStatus.kOptimal, status
                x = np.asarray(solver.getSolution().col_value)
                violation = np.einsum("ij,j->i", mat, x) - bounds
                if active:
                    violation[active] = 0
                add = np.argsort(violation)[-8:]
                add = add[violation[add] > 1e-7]
                if not len(add):
                    if separate and self.k >= 8 and nr > len(minimal):
                        bound = float(bounds[0])
                        count = lib.lattice_separate(
                            self.context,
                            self.weights(x),
                            bound,
                            len(separated),
                            separated,
                        )
                        fresh = [
                            int(j)
                            for j in separated[:count]
                            if j not in extra and j not in sampled
                        ]
                        if fresh:
                            for j, gap in zip(fresh, self.gaps(fresh)):
                                solver.addRow(-np.inf, bound, self.n, columns, gap)
                                extra[j] = gap
                            continue
                    return status
                for t in add:
                    solver.addRow(-np.inf, bounds[t], self.n, columns, mat[t])
                    active.append(int(t))

        status = solve(rhs, separate=use_full)
        if progress and self.nodes % 10 == 1:
            print(
                "covered",
                lib.lattice_known(self.context),
                "of",
                self.goal,
                "node",
                self.nodes,
                "pos",
                len(pos),
                "neg",
                len(neg),
                "rows",
                len(rows),
                "active",
                len(active) + len(extra),
                flush=True,
            )
        if status == highspy.HighsModelStatus.kInfeasible:
            negids = [t for t in active if t < len(rows)]
            posids = [t for t in active if t >= len(rows)]
            mat = np.vstack([mat[negids], *extra.values(), mat[posids]])
            pos = [pos[t - len(rows)] for t in posids]
            rows = [rows[t] for t in negids] + list(extra)
            coeff = integer_dual(mat, len(rows))
            return (
                "leaf",
                [(i, v) for i, v in zip(rows, coeff) if v],
                [(i, v) for i, v in zip(pos, coeff[len(rows) :]) if v],
            )
        assert status == highspy.HighsModelStatus.kOptimal, status
        x = np.asarray(solver.getSolution().col_value)
        rng = np.random.default_rng(
            43 + (self.nodes if random_seed is None else random_seed)
        )
        known = lib.lattice_known(self.context)
        samples = np.r_[
            rng.integers(0, self.goal, 6000), rng.integers(self.goal, self.size, 2000)
        ]
        samples = np.unique(samples)
        table, sizes = self.query(samples)
        ok = (sizes > known) & (sizes < self.goal) & (self.sums(x, table) >= -1e-7)
        options = np.flatnonzero(ok)
        if not len(options):
            # Sampling can miss the last useful box. Inspect the full domain
            # in bounded batches before retrying with the complete antichain.
            for start in range(0, self.size, 65536):
                samples = np.arange(
                    start, min(start + 65536, self.size), dtype=np.int32
                )
                table, sizes = self.query(samples)
                ok = (
                    (sizes > known)
                    & (sizes < self.goal)
                    & (self.sums(x, table) >= -1e-7)
                )
                options = np.flatnonzero(ok)
                if len(options):
                    break
            else:
                if not all_rows:
                    return self.branch(
                        pos,
                        neg,
                        all_rows=True,
                        random_seed=random_seed,
                        progress=progress,
                    )
                raise RuntimeError(
                    f"full separation found no advancing pivot at node {self.nodes}"
                )
        options = options[np.argsort(-sizes[options], kind="stable")]
        candidate = int(samples[options[0]])
        columns = np.arange(self.n, dtype=np.int32)
        row_count = solver.getNumRow()
        solver.changeRowsBounds(
            row_count,
            np.arange(row_count, dtype=np.int32),
            np.full(row_count, -np.inf),
            np.zeros(row_count),
        )
        closed = np.zeros(len(mat))
        solver.addRow(1, 1, self.n, columns, np.ones(self.n))
        sample = options[
            np.sort(rng.choice(len(options), min(250, len(options)), replace=False))
        ]
        ordered = (
            np.r_[options[:8], sample, options] if use_full else np.r_[sample, options]
        )
        for i in ordered:
            if not ok[i]:
                continue
            j = int(samples[i])
            solver.changeColsCost(self.n, columns, self.gaps([j])[0])
            status = solve(closed, separate=True) if use_full else run_model(solver)
            assert status == highspy.HighsModelStatus.kOptimal, status
            if solver.getObjectiveValue() >= -1e-8:
                candidate = j
                break
            ix = options[ok[options]]
            ok[ix] &= (
                self.sums(np.asarray(solver.getSolution().col_value), table[ix])
                >= -1e-8
            )
        if solver.getObjectiveValue() >= -1e-8:
            # Enlarge the implied-positive box along its best available face.
            # Test the full cone on the small set of adjacent boxes.
            while True:
                pivot = self[candidate]
                adjacent = []
                for c in range(self.k):
                    if pivot[c] + 1 >= (pivot[c + 1] if c + 1 < self.k else self.n):
                        continue
                    adjacent.append(
                        candidate + comb(self.n - pivot[c] - 2, self.k - c - 1)
                    )
                if not adjacent:
                    break
                _, capacity = self.query(adjacent)
                enlarged = False
                for index in np.argsort(-capacity):
                    j = adjacent[index]
                    if capacity[index] >= self.goal:
                        continue
                    solver.changeColsCost(self.n, columns, self.gaps([j])[0])
                    status = solve(closed, separate=use_full)
                    assert status == highspy.HighsModelStatus.kOptimal, status
                    if solver.getObjectiveValue() >= -1e-8:
                        candidate = j
                        enlarged = True
                        break
                if not enlarged:
                    break
        achieved = self.query([candidate])[1][0] - known
        if achieved * 40 < self.goal - known:
            # Tiny implied steps give very deep trees. Branch on a sign that
            # removes substantial portions of the undecided order in both cases.
            trials = options[
                np.sort(rng.choice(len(options), min(160, len(options)), replace=False))
            ]
            unknown = table[sizes < self.goal]
            best = -1
            for i in trials:
                upper = np.count_nonzero(np.all(unknown >= table[i], axis=1))
                score = min(sizes[i] - known, upper * self.goal // max(len(unknown), 1))
                if score > best:
                    best = score
                    candidate = int(samples[i])
        return ("split", candidate)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int)
    parser.add_argument("k", type=int)
    parser.add_argument(
        "--write-lean",
        action="store_true",
        help="write a checked-tree module for this size",
    )
    parser.add_argument(
        "--full-frontier",
        action="store_true",
        help="separate k=8 LPs against every minimal forced-negative box",
    )
    args = parser.parse_args()
    n, k = args.n, args.k
    if not 2 <= k <= 8 or not k <= n <= 39:
        parser.error("the native lattice supports 2 ≤ k ≤ 8 and k ≤ n ≤ 39")
    sys.setrecursionlimit(10000)
    search = LatticeSearch(n, k, full_frontier=args.full_frontier)
    try:
        tree = search.visit()
        print(f"n={n}, k={k}, sign tree nodes={search.nodes}", flush=True)
        if args.write_lean and k >= 7:
            from round6_regions import write_closed_regions

            search.db.commit()
            if not write_closed_regions(n, k):
                raise RuntimeError("incomplete search tree at serialization")
        elif args.write_lean:
            module = HERE.parent / "lean" / "MMSConjecture" / f"Size{n}K{k}.lean"
            proof = render(search, tree)
            with tempfile.NamedTemporaryFile(
                mode="w", dir=module.parent, delete=False
            ) as staged:
                staged.write(proof)
            staged_path = Path(staged.name)
            staged_path.chmod(0o644)
            staged_path.replace(module)
    finally:
        search.close()
