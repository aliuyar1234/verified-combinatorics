"""Search sign certificates for MMS using ordered subsets and LP duality."""

from itertools import combinations
from math import comb, lcm
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog


class Search:
    def __init__(self, n, k):
        self.n, self.k = n, k
        self.goal = comb(n - 1, k - 1)
        self.sets = list(combinations(range(n), k))
        table = np.array(self.sets)
        index = {s: i for i, s in enumerate(self.sets)}
        self.parents = [
            [
                index[s[:j] + (a - 1,) + s[j + 1 :]]
                for j, a in enumerate(s)
                if a and (j == 0 or s[j - 1] < a - 1)
            ]
            for s in self.sets
        ]
        self.down = []
        for i, ps in enumerate(self.parents):
            mask = 1 << i
            for p in ps:
                mask |= self.down[p]
            self.down.append(mask)
        self.gaps = np.empty((len(table), n))
        for j in range(1, n):
            self.gaps[:, j - 1] = n * (table < j).sum(1) - k * j
        self.gaps[:, -1] = k
        self.nodes = 0

    def visit(self, pos=(), neg=()):
        self.nodes += 1
        mask = 0
        for i in pos:
            mask |= self.down[i]
        sizes = [(mask | d).bit_count() for d in self.down]
        forced = set(i for i, v in enumerate(sizes) if v >= self.goal)
        minimal = [
            i for i in sorted(forced) if all(j not in forced for j in self.parents[i])
        ]
        rows = sorted(set(minimal + list(neg)))
        mat = self.gaps[rows]
        if pos:
            mat = np.vstack((mat, -self.gaps[list(pos)]))
        rhs = [-1] * len(rows) + [0] * len(pos)
        model = linprog(np.ones(self.n), A_ub=mat, b_ub=rhs, method="highs")
        if model.status == 2:
            dual = linprog(
                np.ones(len(mat)),
                A_ub=-mat.T,
                b_ub=np.zeros(self.n),
                A_eq=[[1] * len(rows) + [0] * len(pos)],
                b_eq=[1],
                method="highs",
            )
            assert dual.success
            vals = [Fraction(v).limit_denominator(10**7) for v in dual.x]
            mult = lcm(*(v.denominator for v in vals))
            coeff = [int(v * mult) for v in vals]
            assert all(
                sum(int(a) * b for a, b in zip(col, coeff)) >= 0 for col in mat.T
            )
            return (
                "leaf",
                [(i, v) for i, v in zip(rows, coeff) if v],
                [(i, v) for i, v in zip(pos, coeff[len(rows) :]) if v],
            )
        assert model.success
        sums = self.gaps @ model.x
        options = [
            i
            for i, v in enumerate(sizes)
            if mask.bit_count() < v < self.goal and sums[i] >= -1e-7
        ]
        # Prefer a pivot whose negative branch already contradicts the root inequalities.
        options.sort(key=lambda i: sizes[i], reverse=True)
        j = options[0]
        possible = sums >= -1e-7
        for i in options:
            if not possible[i] or self.sets[i][0] != 0:
                continue
            test = linprog(
                np.ones(self.n),
                A_ub=np.vstack((mat, self.gaps[i])),
                b_ub=rhs + [-1],
                method="highs",
            )
            if test.status == 2:
                j = i
                break
            possible &= self.gaps @ test.x >= -1e-7
        return ("split", j, self.visit(pos + (j,), neg), self.visit(pos, neg + (j,)))


def emit(search, tree):
    n, k = search.n, search.k
    sets = search.sets

    def literal(i):
        return str(list(sets[i])).replace(" ", "")

    def weight(i):
        return "(" + "+".join(f"w {a}" for a in sets[i]) + ")"

    total = "(" + " + (".join(f"w {a}" for a in range(n)) + " + 0" + ")" * n
    out = [
        f"private theorem size_{n}_{k} : MMSHolds {n} {k} := by",
        "  apply sorted_indices",
        "  intro w hs hsum",
        "  apply Classical.byContradiction; intro hno",
        f"  change 0 ≤ {total} at hsum",
    ]

    def prove(node, positive, negative, indent):
        line = lambda text: out.append(indent + text)
        if node[0] == "split":
            _, j, left, right = node
            line(f"by_cases h{j} : 0 ≤ {weight(j)}")
            line("·")
            prove(left, positive + [j], negative, indent + "  ")
            line("·")
            line(f"  have neg{j} : {weight(j)} < 0 := Int.lt_of_not_ge h{j}")
            prove(right, positive, negative + [j], indent + "  ")
            return
        _, neg, pos = node
        previous = {}
        for j, _ in neg:
            if j in negative:
                continue
            active = []
            mask = search.down[j]
            while mask.bit_count() < search.goal:
                i = max(positive, key=lambda i: (mask | search.down[i]).bit_count())
                active.append(i)
                mask |= search.down[i]
            active = tuple(sorted(active))
            known = "[" + ",".join(map(literal, active)) + "]"
            if active not in previous:
                name = "known" + str(len(previous))
                previous[active] = name
                line(
                    f"have {name} : ∀ t ∈ ({known} : List (List (Fin {n}))), 0 ≤ subsetSum w t := by"
                )
                if not active:
                    line("  simp")
                else:
                    line(
                        "  intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht"
                    )
                    line(
                        "  rcases ht with " + "|".join(["rfl"] * len(active))
                        if len(active) > 1
                        else "  subst t"
                    )
                    line(
                        "  all_goals simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]; omega"
                    )
            line(
                f"have neg{j} := forced_negative_fast hs hno {known} {literal(j)} {previous[active]} (by simp) (by decide)"
            )
            line(
                f"simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at neg{j}"
            )
        counts = [0] * n
        lower = []
        for sign, items in [(1, neg), (-1, pos)]:
            for j, v in items:
                for a in sets[j]:
                    counts[a] += sign * v
                lower.append((sign * v * n, weight(j)))
        total_scale = sum(counts)
        assert total_scale >= 0
        upper = [(total_scale, total)] if total_scale else []
        for a in range(n - 1):
            d = n * sum(counts[: a + 1]) - (a + 1) * total_scale
            assert d >= 0
            if d:
                upper.append((d, f"(w {a}-w {a + 1})"))

        def definition(name, terms):
            line(f"let {name} : Int :=")
            if not terms:
                line("  0")
            for index, (v, w) in enumerate(terms):
                plus = " +" if index + 1 < len(terms) else ""
                line(f"  ({v}:Int)*{w}{plus}")

        definition("upper", upper)
        definition("lower", lower)
        line("have hpos : 0 ≤ upper := by")
        line("  dsimp only [upper]")
        line("  repeat' first")
        line("    | exact Int.mul_nonneg (by decide) hsum")
        line(
            "    | exact Int.mul_nonneg (by decide) (Int.sub_nonneg_of_le (hs _ _ (by decide)))"
        )
        line("    | apply Int.add_nonneg")
        line("    | decide")
        for j, _ in neg:
            line(f"have n{j} : {weight(j)}<0 := by omega")
        line("have hneg : lower < 0 := by")
        line("  dsimp only [lower]")
        line("  repeat' first")
        line("    | exact Int.mul_neg_of_pos_of_neg (by decide) (by assumption)")
        line(
            "    | exact Int.mul_nonpos_of_nonpos_of_nonneg (by decide) (by assumption)"
        )
        line(
            "    | exact Int.le_of_lt (Int.mul_neg_of_pos_of_neg (by decide) (by assumption))"
        )
        line("    | apply Int.add_neg_of_neg_of_nonpos")
        line("have eq : lower = upper := by dsimp only [lower,upper]; omega")
        line("exact (Int.not_lt_of_ge hpos) (eq ▸ hneg)")

    prove(tree, [], [], "  ")
    return "\n".join(out)


def write_proofs(k):
    from pathlib import Path

    folder = Path(__file__).resolve().parents[1] / "lean" / "MMSConjecture"
    for n in range(4 * k + 1, 5 * k):
        s = Search(n, k)
        tree = s.visit()
        proof = emit(s, tree).replace(
            f"private theorem size_{n}_{k}", f"theorem size_{n}_{k}"
        )
        (folder / f"Size{n}K{k}.lean").write_text(
            "import MMSConjecture.Triples\n\nnamespace MMSConjecture\n\nset_option maxRecDepth 65536\nset_option maxHeartbeats 8000000\n\n"
            + proof
            + "\n\nend MMSConjecture\n"
        )


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("k", type=int, choices=(4, 5))
    parser.add_argument("--write-lean", action="store_true")
    args = parser.parse_args()
    if args.write_lean:
        write_proofs(args.k)
    else:
        for n in range(4 * args.k + 1, 5 * args.k):
            search = Search(n, args.k)
            search.visit()
            print(f"n={n}, k={args.k}, sign tree nodes={search.nodes}", flush=True)
