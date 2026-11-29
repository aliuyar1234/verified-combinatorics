"""Evaluate a square times a witnessed inequality on an exact host distribution."""

import argparse
import itertools
import json
from pathlib import Path

from ch_check import digits, encode


# Codes for four-vertex flags. The first three vertices form a transitive triple.
FEATURE = {31: -1, 49: 1, 211: 1, 274: 1, 355: 1, 607: 1, 688: 1}


def score(certificate):
    p, q = certificate["p"], certificate["q"]
    vertices = range(6)
    total = 0
    for host, weight in certificate["weights"]:
        graph = digits(host, 6)
        for roots in itertools.permutations(vertices, 3):
            u, v, w = roots
            if (graph[u][v], graph[u][w], graph[v][w]) != (1, 1, 1):
                continue
            fresh = [x for x in vertices if x not in roots]
            values = [FEATURE.get(encode(graph, (*roots, x)), 0) for x in fresh]
            for i, z in enumerate(fresh):
                edges = [graph[a][z] for a in roots]
                if all(edge == 1 for edge in edges):
                    continue
                term = q * (2 not in edges) - p
                # Both orders of the two square factors have the same value.
                total += 2 * weight * values[(i + 1) % 3] * values[(i + 2) % 3] * term
    return total


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("distribution", type=Path)
    args = parser.parse_args()
    print(score(json.loads(args.distribution.read_text())))
