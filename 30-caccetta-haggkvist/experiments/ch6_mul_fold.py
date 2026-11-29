"""Absorb each repeated witnessed factor into the two flag extensions.

If a term is W(P)^2 times a weighted square, move one W(P) inside each
copy of the flag sum. Averaging over extension orders gives an unlabeled
flag on the enlarged extension. All flag functions below use W(P)/q, so
the numeric coefficients are compared after clearing the common denominator.
The output itself is an independently checkable integer certificate.
"""

from collections import Counter
from itertools import permutations
from pathlib import Path
from argparse import ArgumentParser
import json
import numpy as np
from ch6_mul_round import table_scores
from ch6_mul_sdp import load_products
from ch6_sdp import CACHE, load_tables
from ch_check import digits, encode, flag


def fold(c, scale):
    p, q = c["p"], c["q"]
    _, gram, _ = load_tables(CACHE / "tables", False)
    labels = {}
    for (r, t), rows in gram.items():
        labels[r, t, (), (6 - r) // 2] = sorted(
            {z for a, b, *_ in rows for z in (a, b)}
        )
    for (_, r, t, k, s, *ps), arr in load_products():
        labels[r, t, tuple(ps), s] = (
            np.union1d(arr[:, 2], arr[:, 3]).tolist() if s else [0]
        )

    def layout(key):
        r, t, ps, s = key
        left = list(ps)
        moved = []
        for m, n in sorted(Counter(ps).items()):
            for _ in range(n // 2):
                left.remove(m)
                left.remove(m)
                moved.append(m)
        if not moved:
            return key, [], tuple(range(r))
        root = digits(t, r)

        def image(perm):
            return tuple(
                sorted(
                    sum(1 << perm[i] for i in range(r) if mask >> i & 1)
                    for mask in left
                )
            )

        dest, perm = min(
            (image(u), u) for u in permutations(range(r)) if encode(root, u) == t
        )
        return (r, t, dest, s + len(moved)), moved, perm

    def transform(src, dst, moved, perm):
        r, t, ps, s = src
        new_s = dst[-1]
        old = labels[src]
        idx = {v: i for i, v in enumerate(old)}
        T = np.zeros((len(labels[dst]), len(old)))
        ext = tuple(permutations(range(r, r + new_s)))
        for i, h in enumerate(labels[dst]):
            graph = digits(h, r + new_s)
            for order in ext:
                code = flag(encode(graph, perm + order[:s]), r + s, r) if s else 0
                z = 1 / len(ext)
                for mask, j in zip(moved, order[s:], strict=True):
                    es = [graph[perm[a]][j] for a in range(r) if mask >> a & 1]
                    z *= 0 if all(x == 1 for x in es) else float(2 not in es) - p / q
                if code not in idx:
                    assert z == 0 or code not in support[src]
                    continue
                T[i, idx[code]] += z
        return T

    def matrix(key, rows):
        idx = {f: i for i, f in enumerate(labels[key])}
        X = np.zeros((len(rows), len(idx)))
        for j, (d, row) in enumerate(rows):
            for f, v in row:
                X[j, idx[f]] = np.sqrt(d) * v
        return X.T @ X

    blocks = {}
    support = {}
    incoming = {}
    kept = {}
    for b in c["squares"] + c["products"]:
        r, t = b["roots"], b["type"]
        parents = tuple(b.get("parents", ()))
        s = b.get("extension", (6 - r) // 2)
        key = r, t, parents, s
        blocks[key] = b["factors"]
        support[key] = {a for _, row in b["factors"] for a, _ in row}
    for key, rows in blocks.items():
        dest, moved, perm = layout(key)
        if not moved:
            kept[key] = rows
            continue
        T = transform(key, dest, moved, perm)
        if dest not in incoming:
            incoming[dest] = np.zeros((len(labels[dest]),) * 2)
        incoming[dest] += T @ matrix(key, rows) @ T.T
    out = dict(
        p=p,
        q=q,
        linear=[[k, t, m, v * scale**2] for k, t, m, v in c["linear"]],
        squares=[],
        products=[],
    )
    for key in sorted(kept.keys() | incoming.keys()):
        r, t, ps, s = key
        if key not in incoming:
            fs = [
                [d * scale**2, row] if not s else [d, [[a, v * scale] for a, v in row]]
                for d, row in kept[key]
            ]
        else:
            Q = incoming[key] + matrix(key, kept.get(key, []))
            ev, evec = np.linalg.eigh(Q)
            if ev[0] < -2e-13 * max(1, ev[-1]):
                raise ValueError((key, ev[0], ev[-1]))
            fs = []
            for w, v in zip(ev, evec.T, strict=True):
                if w <= 0:
                    continue
                x = np.rint(v * np.sqrt(w) * scale)
                row = [
                    [label, int(a)]
                    for label, a in zip(labels[key], x, strict=True)
                    if a
                ]
                if row:
                    fs.append([1, row])
        b = dict(roots=r, type=t, factors=fs)
        if ps:
            b.update(extension=s, parents=list(ps))
        out["products" if ps else "squares"].append(b)
    print(
        "shapes",
        Counter(
            (b["roots"], len(b["parents"]), b["extension"]) for b in out["products"]
        ),
        flush=True,
    )
    scores = table_scores(out)
    best = max((v, h) for h, v in scores.items())
    print("exact maximum", best, flush=True)
    if best[0] >= 0:
        raise ValueError("failed strict negativity")
    return out


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("certificate", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--scale", type=int, default=100000)
    args = parser.parse_args()
    if args.scale <= 0:
        parser.error("scale must be positive")
    result = fold(json.loads(args.certificate.read_text()), args.scale)
    args.output.write_text(json.dumps(result, separators=(",", ":")) + "\n")
