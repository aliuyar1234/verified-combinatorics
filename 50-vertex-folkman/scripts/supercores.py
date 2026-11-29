"""Allow all K4-free edge additions on a twice-punctured 51-vertex graph."""

from pathlib import Path
from itertools import combinations
from neighborhood333 import extend, orbit


def options(rows):
    pairs = []
    for u, v in combinations(range(len(rows)), 2):
        common = rows[u] & rows[v]
        if rows[u] >> v & 1:
            continue
        if not any(common & rows[i] for i in range(len(rows)) if common >> i & 1):
            pairs.append((u, v))

    def rec(idx):
        if idx == len(pairs):
            yield list(rows)
            return
        yield from rec(idx + 1)
        u, v = pairs[idx]
        common = rows[u] & rows[v]
        if not any(common & rows[i] for i in range(len(rows)) if common >> i & 1):
            rows[u] |= 1 << v
            rows[v] |= 1 << u
            yield from rec(idx + 1)
            rows[u] ^= 1 << v
            rows[v] ^= 1 << u

    yield from rec(0)


def main():
    data = list(map(int, Path("data/graph51.txt").read_text().split()))
    reps = sorted({orbit(u, v) for u, v in combinations(range(51), 2)})
    for u, v in reps:
        vs = [w for w in range(51) if w not in (u, v)]
        base = [sum((data[i] >> j & 1) << idx for idx, j in enumerate(vs)) for i in vs]
        num = 0
        for rows in options(base):
            _, s = extend(rows)
            num += 1
            if s is not None:
                print("witness", u, v, rows, s, flush=True)
                return
        print(u, v, "exhausted", num, flush=True)


if __name__ == "__main__":
    main()
