"""Emit the product lookup indices and class evaluator on the existing packed lanes."""

import json
import sys
from pathlib import Path
from gen_product_data import emit, store
from ch_check import digits, encode

CAP = {1: 729, 2: 729, 3: 729, 4: 81}
WIDTH = {1: 10, 2: 12, 3: 15, 4: 16}
OFF = {1: 0, 2: 10, 3: 22, 4: 37}


def build(cert):
    groups = sorted({(b["roots"], b["type"]) for b in cert["products"]})
    K = max([1] + [len(b["parents"]) for b in cert["products"]])
    vals = []
    for e in range(59049):
        g = digits(e, 5)
        val = 0
        for r in range(1, 5):
            pref = [(i, j) for j in range(r, 5) for i in range(r)] + (
                [(1, 2), (3, 4)] if r == 1 else []
            )
            index = encode(g, tuple(range(r))) * CAP[r] + sum(
                g[i][j] * 3**k for k, (i, j) in enumerate(pref)
            )
            val += index << OFF[r]
        vals.append(val)
    lo = vals[:243]
    hi = vals[::243]
    assert all(z == lo[e % 243] + hi[e // 243] for e, z in enumerate(vals))
    stem = (
        store("prodStemLo", lo)
        + store("prodStemHi", hi)
        + "def productStem (e : Nat) := prodStemLo (e%243) + prodStemHi (e/243)\n"
    )
    out = ""
    for r in range(1, 5):
        chain = "0"
        live = 0
        for rr, t in reversed(groups):
            if rr == r:
                chain = f"(if t={t} then prodCache{r}T{t} h v else {chain})"
                live |= 1 << t
        out += f"def productLookup{r} (t h v : Nat) : Int := if ({live} : Nat).testBit t then {chain} else 0\n"
        stem += f"def prodField{r} (z : Nat) := (z >>> {OFF[r]})%{2 ** WIDTH[r]}\n"
    out += "def fastProductKeys (e v : Nat) : Int :=\n  let z := productStem e\n"
    out += (
        "  "
        + " +\n  ".join(
            f"productLookup{r} (prodField{r} z / {CAP[r]}) (prodField{r} z % {CAP[r]}) (v%{3**r})"
            for r in range(1, 5)
        )
        + "\n"
    )
    out += "def productLane (u : Nat) := fastProductKeys ((u >>> 32)%65536) ((u >>> 64)%256)\n"
    out += f"def gatePower : Nat := {cert['q'] ** (K - 1)}\n"
    emit("ProductStem6", ["PackedGram6"], stem)
    emit(
        "ProductLookup6",
        ["ProductStem6"] + [f"ProductValues6_{r}_{t}" for r, t in groups],
        out,
    )


if __name__ == "__main__":
    build(json.loads(Path(sys.argv[1]).read_text()))
