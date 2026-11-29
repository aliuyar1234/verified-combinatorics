"""Exhaustive search for the proposed endpoint-at-cut alpha path."""
from functools import cache


@cache
def endpoint_paths(q):
    # Starting low, the path has floor(q/2)+1 low vertices.
    cut = q // 2
    paths = []

    def visit(labels, used, weights):
        if len(labels) == q + 1:
            paths.append(tuple(labels))
            return
        high = len(labels) % 2
        for x in (range(cut + 1, q + 1) if high else range(cut + 1)):
            w = abs(x - labels[-1])
            if x not in used and w not in weights:
                visit(labels + [x], used | {x}, weights | {w})

    visit([cut], {cut}, set())
    return paths


if __name__ == "__main__":
    for q in range(2, 17):
        paths = endpoint_paths(q)
        hits = [(m, q - m) for m in range(1, q)
                if any(f[m] == (q if m % 2 else 0) for f in paths)]
        print(f"{q} edges: {len(paths)} path(s), feasible (m, c) = {hits}")
        assert hits == [(q - 1, 1)] and len(paths) == 1
