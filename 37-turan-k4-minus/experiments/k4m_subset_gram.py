"""Two-root subset squares. Vertices 2,3 supply independent one-point flags."""

from argparse import ArgumentParser
from itertools import combinations
from pathlib import Path

import numpy as np
from scipy import sparse


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("images", type=Path)
    p.add_argument("tables", type=Path)
    args = p.parse_args()
    triples = sorted(combinations(range(7), 3), key=lambda t: t[::-1])
    images = np.memmap(args.images, mode="r", dtype=np.uint64).reshape(-1, 5040)
    assert len(images) == 8157
    size = np.zeros((len(images), 4), dtype=np.int32)
    edges = np.zeros_like(size)
    for i, row in enumerate(images):

        def edge(*t):
            return ((row >> triples.index(t)) & 1).astype(np.int32)

        pair = 2 * edge(0, 1, 2) + edge(0, 1, 3)
        inside = edge(0, 1, 4) * edge(0, 1, 5) * edge(0, 1, 6)
        size[i] = np.bincount(pair, weights=inside, minlength=4)
        edges[i] = np.bincount(pair, weights=inside * edge(4, 5, 6), minlength=4)
    for name, mat in (("subsetGramSize", size), ("subsetGramEdges", edges)):
        assert np.array_equal(mat[:, 1], mat[:, 2])
        sparse.save_npz(args.tables / (name + ".npz"), sparse.csr_matrix(mat))


if __name__ == "__main__":
    main()
