"""Simultaneous row/column ordering of twin vertices in a rooted Lemke square."""


def inequalities(root):
    x, y = divmod(root, 8)
    twins = [3, 5, 7]
    rows = []
    for trans, a, b in [(False, x, y), (True, y, x)]:
        movable = [u for u in twins if u != a]
        for i, j in zip(movable, movable[1:]):
            w = [0] * 64
            for col in range(8):
                left = 8 * col + i if trans else 8 * i + col
                right = 8 * col + j if trans else 8 * j + col
                w[left] = -8 if col == b else -1
                w[right] = -w[left]
            rows.append(w)
    if x == y:
        # After sorting both axes, transpose preserves their ordering.
        w = [int(v % 8 == x) - int(v // 8 == x) for v in range(64)]
        rows.append(w)
    return rows
