"""Project approximate host probabilities onto the rational out-degree equalities."""

import argparse
import json
from array import array
from collections import Counter
from fractions import Fraction
from math import gcd
from pathlib import Path

import numpy as np

from ch6_hosts import hosts, orbit
from ch_check import digits, pairs


def balance_weights(solution, threshold):
    from scipy import sparse
    from scipy.sparse.linalg import splu
    from ch6_reduced import restricted_basis
    from ch6_sdp import CACHE, load_tables, model

    codes, grams, linear = load_tables(CACHE / "tables", False)
    c = float(threshold)
    A, _, cones = model(codes, grams, linear, c, gram_basis=restricted_basis(c))
    start = 1 + len(codes)
    degree = A[start : start + cones[2].dim]
    E = sparse.vstack([A[:1], degree[solution["keep"]]]).tocsr()
    x = solution["x"].copy()
    scale = np.maximum(x, 1e-15) ** 0.8
    F = E.multiply(scale).tocsr()
    target = np.zeros(E.shape[0])
    target[0] = 1
    return x - scale * (F.T @ splu((F @ F.T).tocsc()).solve(E @ x - target))


def project(solution, threshold, scale, source_threshold=None, balance=False):
    codes = sorted(hosts(6))
    if solution["hosts"].tolist() != codes:
        raise ValueError("expected all hosts in canonical order")
    weights = (
        balance_weights(solution, source_threshold or threshold)
        if balance
        else solution["x"]
    )
    initial = [round(float(x) * scale) for x in weights]
    canonical = array("h", [-1]) * 3**15
    aut = []
    for i, h in enumerate(codes):
        labels = set(orbit(6, h))
        aut.append(720 // len(labels))
        for v in labels:
            canonical[v] = i
    children = []
    edges = []
    subsets = []
    moments = [0] * len(codes)
    places = {(u, v): 3**j for j, (u, v) in enumerate(pairs(6))}
    for i, h in enumerate(codes):
        g = digits(h, 6)
        leaves = [v for v in range(6) if g[v].count(1) == 0 and g[v].count(2) == 1]
        child = None
        if leaves:
            v = leaves[0]
            u = g[v].index(2)
            pair = tuple(sorted((u, v)))
            child = canonical[h - places[pair] * g[pair[0]][pair[1]]]
        children.append(child)
        subs = [0]
        n = 0
        for pair, place in places.items():
            u, v = pair
            digit = g[u][v] * place
            if digit:
                subs.extend([x + digit for x in subs])
                n += 1
        edges.append(n)
        counts = Counter(canonical[z] for z in subs)
        subsets.append(counts)
        for j, count in counts.items():
            moments[j] += count * initial[i]
    p, q = threshold.as_integer_ratio()
    rate = threshold / source_threshold if source_threshold else Fraction(1)
    a, b = rate.as_integer_ratio()
    for i in sorted(range(len(codes)), key=edges.__getitem__):
        child = children[i]
        if child is None:
            moments[i] *= aut[i] * 720 * q**6 * a ** edges[i] * b ** (15 - edges[i])
        else:
            moments[i], rem = divmod(moments[child] * p, q)
            if rem:
                raise ArithmeticError("inexact leaf recursion")
    values = [0] * len(codes)
    for i, counts in enumerate(subsets):
        value, rem = divmod(moments[i], aut[i])
        if rem:
            raise ArithmeticError("inexact automorphism divisor")
        for j, m in counts.items():
            values[j] += (-1) ** (edges[i] - edges[j]) * m * value
    if min(values) < 0 or sum(values) <= 0:
        raise ValueError("projection left the nonnegative simplex")
    d = gcd(*values)
    return dict(
        p=p,
        q=q,
        regular=True,
        weights=[[h, w // d] for h, w in zip(codes, values, strict=True) if w],
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("solution", type=Path)
    parser.add_argument("threshold", type=Fraction)
    parser.add_argument("output", type=Path)
    parser.add_argument("--scale", type=int, default=10**18)
    parser.add_argument(
        "--source-threshold",
        type=Fraction,
        help="rescale unconstrained arc moments from this ratio before imposing the degree equalities",
    )
    parser.add_argument(
        "--balance",
        action="store_true",
        help="project onto the independent degree rows before integer rounding",
    )
    args = parser.parse_args()
    with np.load(args.solution) as sol:
        cert = project(
            sol, args.threshold, args.scale, args.source_threshold, args.balance
        )
    args.output.write_text(json.dumps(cert, separators=(",", ":")) + "\n")
