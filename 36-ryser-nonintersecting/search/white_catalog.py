"""Emit finite witnesses for classification of a seven-row projection."""

import argparse
from itertools import combinations, permutations
from pathlib import Path
from collections import Counter


def pack(xs):
    return sum(v << (3 * i) for i, v in enumerate(xs))


def labels(xs, ys):
    f, g = dict(zip(xs, ys)), dict(zip(ys, xs))
    assert all(g[f[x]] == x for x in xs)
    return (
        sum(y << (3 * x) for x, y in f.items()),
        sum(x << (3 * y) for y, x in g.items()),
    )


def normalize(xs):
    first = {}
    return tuple(first.setdefault(x, i) for i, x in enumerate(xs))


def words():
    patterns = [()]
    for i in range(7):
        patterns = [(*w, v) for w in patterns for v in dict.fromkeys((*w, i))]
    return patterns


def write(path, name, imports, content):
    path.joinpath(name + ".lean").write_text(
        "".join(f"import {i}\n" for i in imports)
        + """
namespace RyserNonIntersecting.WhiteSearch
set_option maxRecDepth 100000
set_option maxHeartbeats 0

"""
        + content
        + "\nend RyserNonIntersecting.WhiteSearch\n"
    )


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("seeds", type=Path)
    ap.add_argument("out", type=Path)
    args = ap.parse_args()
    out = args.out
    out.mkdir(parents=True, exist_ok=True)
    pat = words()
    ps = list(permutations(range(7)))
    catalog = []
    witness = {}
    for line in args.seeds.read_text().splitlines():
        cells = list(map(int, line.split()))
        x, y = tuple(cells[2::4]), tuple(cells[3::4])
        k = len(catalog)
        catalog.append((x, y))
        for order in ps:
            u = normalize([x[i] for i in order])
            if tuple(sorted(Counter(u).values(), reverse=True)) != tuple(
                Counter(u).values()
            ) or u != tuple(sorted(u)):
                continue
            v = normalize([y[i] for i in order])
            inv = tuple(order.index(i) for i in range(7))
            witness.setdefault((u, v), (k, False, inv))
        for order in ps:
            u = normalize([y[i] for i in order])
            if tuple(sorted(Counter(u).values(), reverse=True)) != tuple(
                Counter(u).values()
            ) or u != tuple(sorted(u)):
                continue
            v = normalize([x[i] for i in order])
            inv = tuple(order.index(i) for i in range(7))
            witness.setdefault((u, v), (k, True, inv))
    shapes = []
    first = []
    for w in pat:
        cnt = Counter(w)
        perm = sorted(range(7), key=lambda i: (-cnt[w[i]], w[i], i))
        source = [w[j] for j in perm]
        shape = normalize(source)
        if shape not in shapes:
            shapes.append(shape)
        f, g = labels(source, shape)
        first.append(shapes.index(shape) | pack(perm) << 4 | f << 25 | g << 46)
    name = "RyserNonIntersecting.WhiteClasses."
    cstr = "[" + ",".join(f"({pack(x)},{pack(y)})" for x, y in catalog) + "]"
    write(
        out,
        "Data",
        ["RyserNonIntersecting.WhiteCatalog"],
        f"def catalog : List Shape := {cstr}\n\ndef firstShapes : List Nat := {list(map(pack, shapes))}\n",
    )

    # Break up the checked lookup to limit the amount reduced in each declaration.
    def table(module, predicate, records, signature):
        parts = []
        for i in range(0, len(records), 48):
            key = f"{module.lower()}Rows{i}"
            span = records[i : i + 48]
            parts.append(
                f"private theorem {key} : ∀ w ∈ ((patterns 7).drop {i}).take 48, ∃ z, {predicate} w z = true :=\n"
                f"  list_lookup ({predicate}) _ {span} (by decide +kernel)\n"
            )
        refs = [f"{module.lower()}Rows{i}" for i in range(0, len(records), 48)]
        parts.append(
            f"theorem {signature} : ∀ w ∈ patterns 7, ∃ z, {predicate} w z = true := by\n"
            + f"  apply lookup_chunks (xs := patterns 7) (P := fun w => ∃ z, {predicate} w z = true) 48 "
            + str(len(refs))
            + " (by decide +kernel)\n"
            + "  intro i hi\n  have bound : "
            + " ∨ ".join(f"i = {j}" for j in range(len(refs)))
            + " := by omega\n"
            + "  rcases bound with "
            + "|".join("rfl" for _ in refs)
            + "\n"
            + "\n".join("  · exact " + r for r in refs)
            + "\n"
        )
        write(out, module, [name + "Data"], "\n".join(parts))

    table("First", "firstCheck firstShapes", first, "first_checked")
    for idx, u in enumerate(shapes):
        records = []
        for v in pat:
            tri = next(
                (
                    t
                    for t in combinations(range(7), 3)
                    if len({u[i] for i in t}) == len({v[i] for i in t}) == 3
                ),
                None,
            )
            if tri:
                records.append(pack(tri) << 1)
                continue
            k, flip, perm = witness[u, v]
            x, y = catalog[k]
            a, b = (v, u) if flip else (u, v)
            f, g = labels([a[i] for i in perm], x)
            h, j = labels([b[i] for i in perm], y)
            records.append(
                1
                | k << 1
                | int(flip) << 9
                | pack(perm) << 10
                | f << 31
                | g << 52
                | h << 73
                | j << 94
            )
        table(
            "Second" + str(idx),
            f"secondCheck catalog {pack(u)}",
            records,
            "checked" + str(idx),
        )

    def chain(terms):
        result = "(by simp)"
        for term in reversed(terms):
            result = f"(list_cons_all {term} {result})"
        return result

    body = "theorem whiteSeven {H : PartiteHypergraph 4 m} (hm : H.MatchingAtMost 2)\n    (f : Fin 7 → Fin m) (hf : H.ProjectedMatching 0 1 f) : H.HasTransversalAtMost 5 := by\n  apply Classical.byContradiction\n  intro no\n  apply catalog_sound firstShapes catalog first_checked _ _ H hm no f hf\n"
    body += "  · exact " + chain([f"checked{j}" for j in range(len(shapes))]) + "\n"
    # Use explicit predicate so elaboration does not need higher-order inference
    # from the individual concrete board theorems.
    body += "  · exact " + chain([f"seed{j + 1}" for j in range(len(catalog))]) + "\n"
    write(
        out,
        "Complete",
        ["RyserNonIntersecting.WhiteTrees.Roots", name + "First"]
        + [name + "Second" + str(i) for i in range(len(shapes))],
        body,
    )
    print(
        "first shapes",
        len(shapes),
        "normalized words",
        len(pat),
        "canonical seeds",
        len(catalog),
    )


if __name__ == "__main__":
    main()
