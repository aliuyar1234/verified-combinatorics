"""Test nine projected rows sharing one vertex in a third part.

Input rows (i, i, x, y) omit their common fifth coordinate. In the two
trailing columns, two disjoint rows outside the common vertex must hit at
least five seed rows. The two projected coordinates hit at most four more.
"""

from collections import Counter
from functools import lru_cache
import sys


def side_options(columns):
    yield 0, 0
    for i, (vertex, rows) in enumerate(columns):
        yield vertex, rows
        for second, other in columns[:i]:
            yield vertex | second, rows | other


def closure(row_pairs):
    left, right = {}, {}
    for i, (x, y) in enumerate(row_pairs):
        left[x] = left.get(x, 0) | (1 << i)
        right[y] = right.get(y, 0) | (1 << i)
    if len(left) + len(right) <= 7:
        # Every row outside the common vertex must use a trailing seed
        # vertex: it meets at least three of the nine projected rows.
        return "single"
    sides = []
    offset = 0
    for rows in [left, right]:
        sides.append(list(side_options([(1 << (offset + i), hit)
                                        for i, hit in enumerate(rows.values())])))
        offset += len(rows)
    # Store all allowed supports, including those that omit one or both
    # labels in either part because their labels are fresh.
    candidates = sorted((a | b for a, hit_a in sides[0] for b, hit_b in sides[1]
                         if (hit_a | hit_b).bit_count() >= 5), key=int.bit_count)

    @lru_cache(None)
    def blocked(query):
        for support in candidates:
            if query & support:
                continue
            if query.bit_count() == 3:
                return False
            while support:
                vertex = support & -support
                if blocked(query | vertex):
                    return True
                support ^= vertex
            return False
        return True

    return "pair" if blocked(0) else "open"


def main():
    counts = Counter()
    for line in sys.stdin:
        values = list(map(int, line.split()))
        if len(values) != 36 or values[0::4] != list(range(9)) or values[1::4] != list(range(9)):
            raise ValueError("expected nine projected rows")
        counts[closure(list(zip(values[2::4], values[3::4])))] += 1
    print(dict(sorted(counts.items())))


if __name__ == "__main__":
    main()
