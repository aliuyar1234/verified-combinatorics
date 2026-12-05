"""Independently check the shipped orbit-triangular factors using Python integers."""

from pathlib import Path
from struct import unpack_from

import numpy as np

from fiber import orbits


ROOT = Path(__file__).resolve().parents[1]
DIRECTORY = ROOT / "certificates" / "triangular652"
PERIOD = 13
WIDTH = 160
BASE = 1 << WIDTH
BIAS = 1 << 81
SCALE = 1 << 80
ERROR = 1 << 53
PIVOT_FLOOR = 1 << 88


def compact_integers(path):
    data = path.read_bytes()
    position = 0
    while position < len(data):
        length, negative, skipped = unpack_from("<IBH", data, position)
        position += 7
        assert negative in (0, 1)
        expanded = np.empty((length, 20), dtype=np.uint8)
        for start in range(0, length, 64):
            width = data[position]
            position += 1
            assert 0 < width <= 20
            block = expanded[start : start + 64]
            stored = np.frombuffer(data, np.uint8, len(block) * width, position)
            position += len(block) * width
            block[:, :width] = stored.reshape(len(block), width)
            block[:, width:] = np.where(block[:, width - 1 : width] >= 128, 255, 0)
        value = int.from_bytes(expanded.tobytes(), "little") << (WIDTH * skipped)
        yield -value if negative else value
    assert position == len(data)


def group_integers(path):
    data = path.read_bytes()
    position = 0
    while position < len(data):
        count, negative, shift = unpack_from("<QBQ", data, position)
        start = position + 17
        position = start + 8 * count
        assert negative in (0, 1) and position <= len(data)
        value = int.from_bytes(data[start:position], "little") << shift
        yield -value if negative else value


def graph_rows():
    edges, ids, rotations, _ = orbits(652, 4, audit=True)
    weights = [
        int(x) for x in (ROOT / "certificates/weights652.txt").read_text().split()
    ]
    classes = []
    for a, b in edges:
        lo, hi = sorted((a % 5, b % 5))
        classes.append(hi * (hi - 1) // 2 + lo)
    sizes = [PERIOD * classes.count(c) for c in range(10)]
    rows = [{(i, 0): 2 - 49 * sizes[c]} for i, c in enumerate(classes)]
    for ids_t, rot_t, w in zip(ids, rotations, weights, strict=True):
        triangle = [(int(i), int(r)) for i, r in zip(ids_t, rot_t, strict=True)]
        for i, a in triangle:
            row = rows[i]
            row[i, 0] -= w
            for j, b in triangle:
                key = (j, (b - a) % PERIOD)
                row[key] = row.get(key, 0) + 3 * w
    assert len(rows) == 3235 and len(weights) == 18789
    return rows, classes


def positive_local_pivot(pivot):
    # The quadratic form uses the symmetric part of the 13-by-13 pivot.
    matrix = [
        [
            pivot[(s - r) % PERIOD]
            + pivot[(r - s) % PERIOD]
            - (2 * PIVOT_FLOOR if r == s else 0)
            for s in range(PERIOD)
        ]
        for r in range(PERIOD)
    ]
    previous = 1
    for k in range(PERIOD):
        diagonal = matrix[k][k]
        assert diagonal > 0
        for i in range(k + 1, PERIOD):
            for j in range(k + 1, PERIOD):
                value = diagonal * matrix[i][j] - matrix[i][k] * matrix[k][j]
                matrix[i][j], remainder = divmod(value, previous)
                assert remainder == 0
        previous = diagonal


def main():
    rows, classes = graph_rows()
    n = len(rows)
    physical = n * PERIOD
    assert physical**2 * BIAS * ERROR <= SCALE * PIVOT_FLOOR
    assert all(abs(c) < 2**49 for row in rows for c in row.values())
    assert physical * 2**49 * BIAS + ERROR < BASE // 2
    ones = ((1 << (WIDTH * n)) - 1) // (BASE - 1)
    mask = (2 * BIAS - 1) * ones
    factors = [[] for _ in range(PERIOD)]
    sums = [0] * 10
    for start in range(0, n, 64):
        entries = compact_integers(DIRECTORY / f"Raw{start:04}.bin")
        for i in range(start, min(start + 64, n)):
            prefix = (1 << (WIDTH * i)) - 1
            for s in range(PERIOD):
                value = next(entries)
                unsigned = value + BIAS * ones
                assert 0 <= unsigned and unsigned & mask == unsigned
                assert unsigned & prefix == BIAS * (prefix // (BASE - 1))
                digit = (unsigned >> (WIDTH * i)) & (BASE - 1)
                assert digit - BIAS == (SCALE if s == 0 else 0)
                factors[s].append(value)
                sums[classes[i]] += value
        assert next(entries, None) is None
    assert sums == list(group_integers(DIRECTORY / "groups.bin"))
    high = BASE // 2
    offset = (high + ERROR) * ones
    exceptional = 0
    for i, row in enumerate(rows):
        shift = WIDTH * i
        selected = high * (ones - ((1 << (shift + WIDTH)) - 1) // (BASE - 1))
        pivots = []
        for s in range(PERIOD):
            product = 49 * sums[classes[i]] + sum(
                c * factors[(s - d) % PERIOD][j] for (j, d), c in row.items()
            )
            assert (offset + product) & selected == selected
            assert (offset - product) & selected == selected
            pivots.append(((product + high * ones) >> shift & (BASE - 1)) - high)
        if pivots[0] - sum(abs(v) for v in pivots[1:]) < PIVOT_FLOOR:
            positive_local_pivot(pivots)
            exceptional += 1
    print(
        f"Verified {physical} factor rows and {n} local pivots. "
        f"{exceptional} required fraction-free elimination."
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    main()
