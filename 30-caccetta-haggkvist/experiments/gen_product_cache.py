"""Cache scores by the arcs incident to the roots, plus internal flag arcs."""

from collections import defaultdict
from itertools import combinations
from pathlib import Path
import argparse
import json
import sys

from ch6_mul_verify import factors
from ch_check import digits, encode, flag
from ch6_lean_windows import windows
from gen_product_data import emit, store


def loc(r, mask, edges, p, q):
    rel = [edges[i] for i in range(r) if mask >> i & 1]
    return 0 if all(x == 1 for x in rel) else q * int(2 not in rel) - p


def projection_values(cert):
    K = max([1] + [len(b["parents"]) for b in cert["products"]])
    groups = factors(cert)
    rootgroups = defaultdict(list)
    for (r, t, k, s), items in groups.items():
        for parents, dot in items:
            rootgroups[r, t].append((s, parents, dot))
    p, q = cert["p"], cert["q"]
    for (r, t), blocks in sorted(rootgroups.items()):
        pref = [(i, j) for j in range(r, 5) for i in range(r)] + (
            [(1, 2), (3, 4)] if r == 1 else []
        )
        base = digits(0, 6)
        root = digits(t, r)
        for i, j in combinations(range(r), 2):
            base[i][j] = root[i][j]
            base[j][i] = root[j][i]
        B = 3**r
        locs = [
            [loc(r, m, [v // 3**i % 3 for i in range(r)], p, q) for v in range(B)]
            for m in range(1 << r)
        ]
        masks = sorted({parents[-1] for s, parents, dot in blocks})
        values = []
        prefvalues = []
        for h in range(3 ** len(pref)):
            g = [row[:] for row in base]
            for j, (u, v) in enumerate(pref):
                e = h // 3**j % 3
                g[u][v] = e
                g[v][u] = (-e) % 3
            coeff = defaultdict(int)
            for s, parents, dot in blocks:

                def label(off):
                    return (
                        flag(
                            encode(g, tuple(range(r)) + tuple(range(off, off + s))),
                            r + s,
                            r,
                        )
                        if s
                        else 0
                    )

                key = tuple(sorted((label(r), label(r + s))))
                v = dot.get(key, 0) * q ** (K - len(parents))
                for j, m in enumerate(parents[:-1]):
                    off = r + 2 * s + j
                    ed = sum(g[i][off] * 3**i for i in range(r))
                    v *= locs[m][ed]
                coeff[parents[-1]] += v
            prefvalues.extend(coeff[m] for m in masks)
            values.extend(
                sum(w * locs[m][z] for m, w in coeff.items()) for z in range(B)
            )
        yield (
            r,
            t,
            values,
            prefvalues,
            [locs[m][v] for v in range(B) for m in masks],
            len(masks),
        )


def build(cert):
    for r, t, vals, pre, test, ng in projection_values(cert):
        name = f"prodCache{r}T{t}"
        V = 3**r
        P = max(map(abs, pre))
        T = max(map(abs, test))
        offset = ng * P * T
        bits = max(1, (2 * offset).bit_length())
        cap = len(vals) // V

        def pack(values):
            return sum(z << (bits * i) for i, z in enumerate(values))

        rows = [
            pack([z + offset for z in vals[i * V : (i + 1) * V]]) for i in range(cap)
        ]
        cols = [pack(test[i::ng]) for i in range(ng)]
        off = pack([offset] * V)
        assert all(
            row == off + sum(z * c for z, c in zip(pre[h * ng : (h + 1) * ng], cols))
            for h, row in enumerate(rows)
        )

        def tree(items, start=0):
            if len(items) == 1:
                return str(items[0])
            mid = len(items) // 2
            return f"(if i<{start + mid} then {tree(items[:mid], start)} else {tree(items[mid:], start + mid)})"

        body = f"private def {name}Row (i : Nat) : Nat := {tree(rows)}\n"
        body += f"private def {name}Column (i : Nat) : Int := {tree(cols)}\n"
        for part, zs in [("Pre", pre), ("Test", test)]:
            body += store(
                name + part + "Num", [2 * v if v >= 0 else -2 * v - 1 for v in zs]
            )
            body += f"def {name}{part} (h : Nat) : List Int := (List.range {ng}).map (fun i => unzig ({name}{part}Num (h*{ng}+i)))\n"
        body += f"def {name}Table : DotTable := ⟨{ng},{V},{bits},{P},{T},fun h i => unzig ({name}PreNum (h*{ng}+i)),fun v i => unzig ({name}TestNum (v*{ng}+i)),{name}Row,{name}Column⟩\n"
        body += f"def {name} (h v : Nat) : Int := {name}Table.atCell h v\n"
        emit(f"ProductValues6_{r}_{t}", ["ProductGram6", "ProductRadix6"], body)
        # Prefix coefficients require a full interpretation just once per five-root pattern.
        p, q = cert["p"], cert["q"]
        cap = len(vals) // (3**r)
        body = windows(
            "pre",
            cap,
            16,
            f"decide ({name}Pre h = prod{r}T{t}Groups.map (prev{r} {p} {q} {t} h))",
        )
        body += f"""private theorem testChecked : everyNat {3**r} (fun v => decide ({name}Test v = prod{r}T{t}Groups.map (last{r} {p} {q} {t} v))) = true := by decide +kernel
"""
        body += f"private theorem commonChecked : {name}Table.common=true := by decide +kernel\n"
        body += windows("row", cap, 32, f"{name}Table.rowOK h")
        body += f"""
theorem {name}_ok (h v : Nat) (hh : h<{cap}) (hv : v<{3**r}) :
    {name} h v = groupScore (fun _ => prod{r}T{t}) {p} {q} (pattern{r} {t} h v) := by
  rw [show prod{r}T{t} = tailBlocks prod{r}T{t}Groups by rfl, patternTail{r},
    ← of_decide_eq_true (everyNat_spec preChecked h hh), ← of_decide_eq_true (everyNat_spec testChecked v hv)]
  rw [{name}Pre,{name}Test,productDot_map]
  exact {name}Table.cell_eq commonChecked h v hv (everyNat_spec rowChecked h hh)
"""
        emit(
            f"ProductRows6_{r}_{t}",
            [f"ProductValues6_{r}_{t}", f"ProductData6_{r}_{t}", "ProductTailPattern6"],
            body,
        )


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("certificate", type=Path)
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    build(json.loads(p.parse_args().certificate.read_text()))
