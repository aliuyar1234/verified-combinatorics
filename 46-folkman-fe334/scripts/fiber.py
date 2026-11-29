"""Cyclic edge and triangle orbits of the punctured circulants."""

from itertools import combinations
import numpy as np
from candidates import graph

SCALE = 10**10


def orbits(order=781, separation=1, audit=False, *, details=False):
    ns = graph("785")
    vertices = set(range(785)) - set(range(0, 785, 157))
    if order in (591, 781):
        period, translation, exponent = 195, 157, 4
    elif order in (651, 656, 716):
        period, translation, exponent = 65, 157, 12
    elif order in (604, 617, 630, 643, 652, 653, 654, 655, 664, 677, 690):
        period, translation, exponent = 13, 0, 12
    else:
        raise ValueError(order)
    if order <= 716:
        vertices -= {
            (pow(53, 12 * i, 785) + 157 * j) % 785 for i in range(13) for j in range(5)
        }
    if order in (664, 677, 690):
        vertices -= {
            pow(53, 12 * i + j, 785)
            for i in range(13)
            for j in range(1, (716 - order) // 13 + 1)
        }
    if order <= 656 and order != 651:
        vertices.update(range(0, 785, 157))
    if order <= 656:
        vertices -= {
            (pow(53, 12 * i + separation, 785) + 157 * j) % 785
            for i in range(13)
            for j in range(5)
        }
    if order in (604, 617, 630, 643):
        extra = [e for e in range(1, 12) if e != separation]
        vertices -= {
            pow(53, 12 * i + e, 785)
            for i in range(13)
            for e in extra[: (656 - order) // 13]
        }
    if 652 <= order <= 655:
        vertices -= {157 * j for j in range(656 - order)}
    if order == 591:
        if separation != 4:
            raise ValueError("order 591 uses exponents 0, 4, 8")
        vertices -= {
            (pow(53, 12 * i + 8, 785) + 157 * j) % 785
            for i in range(13)
            for j in range(5)
        }
    # The multiplier fixes the five classes; translation cycles through them.
    a = pow(53, exponent, 785)
    move = [(a * i + translation) % 785 for i in range(785)]

    def orbit(obj):
        for k in range(period):
            yield tuple(sorted(obj)), k
            obj = tuple(move[i] for i in obj)

    ereps, edges = [], {}
    for i in sorted(vertices):
        for j in sorted(ns[i] & vertices):
            if i >= j or (i, j) in edges:
                continue
            for e, k in orbit((i, j)):
                assert e not in edges
                edges[e] = (len(ereps), k)
            ereps.append((i, j))
    # Canonical representative triangles only need to meet a representative edge.
    tris = set()
    for i, j in ereps:
        for k in ns[i] & ns[j] & vertices:
            tri = (i, j, k)
            # Move each of its three edges to the corresponding representative.
            shifts = [edges[tuple(sorted(e))][1] for e in combinations(tri, 2)]
            forms = []
            for r in shifts:
                f = pow(a, (-r) % period, 785)
                forms.append(
                    tuple(sorted((f * x - translation * r) % 785 for x in tri))
                )
            tris.add(min(forms))
    tris = sorted(tris)
    if audit:
        # Independently enumerate all physical triangles and exhaust this set
        # by expanding the representatives. A repeated or missing copy fails.
        physical_edges = {(i, j) for i in vertices for j in vertices & ns[i] if i < j}
        assert set(edges) == physical_edges
        physical_triangles = {
            (i, j, k)
            for i, j in physical_edges
            for k in vertices & ns[i] & ns[j]
            if j < k
        }
        for tri in tris:
            for translated, _ in orbit(tri):
                physical_triangles.remove(translated)
        assert not physical_triangles
        assert len(vertices) == order - 1
    ix, offsets, color = [], [], []
    for tri in tris:
        ids, shifts, types = [], [], []
        for k in range(3):
            i, j = tri[(k + 1) % 3], tri[(k + 2) % 3]
            e, r = edges[tuple(sorted((i, j)))]
            ids.append(e)
            shifts.append(r)
            # Use color labels in the edge representative's frame.
            v = (tri[k] - translation * r) % 5
            u, t = (x % 5 for x in ereps[e])
            types.append(v - int(u < v) - int(t < v))
        ix.append(ids)
        offsets.append(shifts)
        color.append(types)
    if details:
        return vertices, tris, edges, move
    return ereps, np.array(ix), np.array(offsets), np.array(color)


def kernel_signs(ereps):
    from itertools import permutations

    signs = []
    for tail in permutations(range(1, 5)):
        if tail[0] > tail[-1]:
            continue
        p = (0,) + tail
        red = {frozenset(pair) for pair in zip(p, p[1:] + p[:1])}
        signs.append(
            [
                [
                    1
                    if frozenset(((u + 157 * j) % 5, (v + 157 * j) % 5)) in red
                    else -1
                    for u, v in ereps
                ]
                for j in range(5)
            ]
        )
    return np.array(signs)


def coefficients(ereps, edge_ids, offsets, W, period=195):
    m = len(ereps)
    # 3 times the triangle Gram matrix minus the weighted degree diagonal.
    M = np.zeros((period, m, m), dtype="int64")
    for i in range(3):
        np.add.at(M[0], (edge_ids[:, i], edge_ids[:, i]), -W)
        for j in range(3):
            np.add.at(
                M,
                (
                    (offsets[:, j] - offsets[:, i]) % period,
                    edge_ids[:, i],
                    edge_ids[:, j],
                ),
                3 * W,
            )
    return M
