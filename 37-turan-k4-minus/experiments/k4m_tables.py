"""Build seven-vertex flag, stationarity, local curvature and induction tables."""

from itertools import combinations, permutations
from math import comb
from pathlib import Path
import argparse
import numpy as np
import scipy.sparse as sp

parser = argparse.ArgumentParser()
parser.add_argument("hosts", type=Path)
parser.add_argument("images", type=Path)
parser.add_argument("out", type=Path)
parser.add_argument(
    "--full", action="store_true", help="retain all labeled roots in ordinary flags"
)
args = parser.parse_args()
args.out.mkdir(exist_ok=True, parents=True)
hosts = {k: [] for k in range(1, 8)}
hosts[1] = [0]
for line in args.hosts.read_text().splitlines():
    n, mask = map(int, line.split())
    hosts[n].append(mask)
triples = sorted(combinations(range(7), 3), key=lambda t: t[::-1])
index = {t: i for i, t in enumerate(triples)}
order = list(permutations(range(7)))
perm_index = {p: i for i, p in enumerate(order)}


def reorder(p):
    # Images store old -> new. To read slots in order p, relabel the image.
    return [perm_index[tuple(p.index(i) for i in image)] for image in order]


def bit(a, b, c):
    return index[tuple(sorted((a, b, c)))]


def images(mask, k, group):
    edges = [t for i, t in enumerate(triples[: comb(k, 3)]) if mask >> i & 1]
    return {sum(1 << bit(*(p[v] for v in t)) for t in edges) for p in group}


def orbit_ids(k, colors):
    perms = list(permutations(range(k)))
    group = [p for p in perms if all(colors[i] == colors[p[i]] for i in range(k))]
    lookup = np.full(1 << comb(k, 3), -1, dtype=np.int32)
    for h in hosts[k]:
        unseen = images(h, k, perms)
        while unseen:
            orbit = images(next(iter(unseen)), k, group)
            lookup[list(orbit)] = min(orbit)
            unseen -= orbit
    return lookup


host_images = np.memmap(
    args.images, dtype=np.uint64, mode="r", shape=(len(hosts[7]), 5040)
)


def edges(m, a, b, c):
    return ((m >> bit(a, b, c)) & 1).astype(np.int32)


def prefix(m, k):
    return (m & ((1 << comb(k, 3)) - 1)).astype(np.int32)


def save_rows(name, func, ncols):
    data, indices, offsets = [], [], [0]
    for m in host_images:
        cols, vals = func(m)
        row = np.bincount(cols, weights=vals, minlength=ncols)
        nz = np.flatnonzero(row)
        data.append(row[nz].astype(np.int32))
        indices.append(nz.astype(np.int32))
        offsets.append(offsets[-1] + len(nz))
    mat = sp.csr_matrix(
        (np.concatenate(data), np.concatenate(indices), offsets),
        shape=(len(host_images), ncols),
    )
    sp.save_npz(args.out / (name + ".npz"), mat)
    print(name, mat.shape, mat.nnz, flush=True)


def gram(r, hessian):
    k = r + 1 if hessian else (7 + r) // 2
    # For the curvature block the anchor is root 0. Its symmetries must fix it.
    colors = (
        list(range(r)) if args.full else ([0] + [1] * (r - 1) if hessian else [0] * r)
    ) + [9] * (k - r)
    lut = orbit_ids(k, colors)
    if args.full:
        root_types = {min(images(h, r, permutations(range(r)))) for h in hosts[r]}
    else:
        root_types = set(orbit_ids(r, colors[:r]).tolist()) - {-1}
    # Canonicalize the labeled root type first. The flag orbit may then use
    # root automorphisms, because its lowest root-type bits need not be minimal.
    sizes, lookups = [], {}
    for t in sorted(root_types):
        ids = np.arange(len(lut))
        valid = (lut >= 0) & ((ids & ((1 << comb(r, 3)) - 1)) == t)
        if not np.any(valid):
            continue
        _, labels = np.unique(lut[valid], return_inverse=True)
        lookup = np.full(len(lut), -1, dtype=np.int32)
        lookup[valid] = labels
        lookups[t] = lookup
        sizes.append(int(labels.max() + 1))
    dim = sum(d * d for d in sizes)
    left = np.zeros(len(lut), dtype=np.int32)
    right = np.zeros(len(lut), dtype=np.int32)
    ok = np.zeros(len(lut), dtype=bool)
    offset = 0
    for lookup, d in zip(lookups.values(), sizes):
        valid = lookup >= 0
        left[valid] = offset + d * lookup[valid]
        right[valid] = lookup[valid]
        ok[valid] = True
        offset += d * d
    perm = reorder(tuple(range(r)) + tuple(range(k, 7)) + tuple(range(r, k)))

    def row(m):
        left_flags = prefix(m, k)
        v = ok[left_flags]
        rr = prefix(m[perm], k)
        value = (
            (edges(m, 0, 5, 6) + edges(m, 0, 4, 6) - edges(m, 4, 5, 6))[v]
            if hessian
            else None
        )
        return (left[left_flags] + right[rr])[v], value

    name = ("curvature" if hessian else "gram") + str(r)
    np.savetxt(args.out / (name + ".dims"), sizes, fmt="%d")
    save_rows(name, row, dim)


for r in (1, 3, 5):
    gram(r, False)
gram(4, True)


def rooted(name, k, colors, term):
    ids = orbit_ids(k, colors)
    reps = np.unique(ids[ids >= 0])
    np.savetxt(args.out / (name + ".labels"), reps, fmt="%d")
    classes = np.searchsorted(reps, ids)

    def row(m):
        return classes[prefix(m, k)], term(m)

    save_rows(name, row, len(reps))


rooted("degrees", 5, [0, 1, 2, 2, 2], lambda m: edges(m, 0, 5, 6) - edges(m, 1, 5, 6))
rooted("degreefloor", 5, [0, 1, 1, 1, 1], lambda m: edges(m, 0, 5, 6))
rooted("degreeweight", 5, [0, 1, 1, 1, 1], lambda m: np.ones(len(m), dtype=int))
for delta in ((1, 1, -2), (1, 2, -3), (1, 1, -1, -1)):
    colors = list(delta) + [0] * (6 - len(delta))

    def curvature(m):
        return sum(
            -a * b * edges(m, i, j, 6)
            for (i, a), (j, b) in combinations(enumerate(delta), 2)
        )

    rooted("local" + "".join(map(str, delta)), 6, colors, curvature)

# Unions of 1, 2 or 3 pair neighborhoods with common root 0.
for count in (1, 2, 3):

    def indicator(m):
        inside = np.ones(len(m), dtype=np.int32)
        for x in (4, 5, 6):
            inside *= np.maximum.reduce(
                [edges(m, 0, j, x) for j in range(1, count + 1)]
            )
        return inside

    colors = [0] + [1] * count + [2] * (3 - count)
    rooted("subsetsize" + str(count), 4, colors, indicator)
    rooted(
        "subsetedges" + str(count),
        4,
        colors,
        lambda m: indicator(m) * edges(m, 4, 5, 6),
    )
