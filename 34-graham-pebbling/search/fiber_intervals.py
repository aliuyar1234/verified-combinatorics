"""Exact integer interval propagation for nonnegative row scores."""


class Intervals:
    def __init__(self, rows, units, order_rows):
        self.units = units
        self.rows = [
            (i, [(units[v], int(k)) for v, k in enumerate(row) if k])
            for i, row in enumerate(rows)
            if i not in units
        ]
        lookup = {tuple(row): i for i, row in enumerate(rows)}
        self.order = []
        for w in order_rows:
            low = tuple(max(int(t), 0) for t in w)
            high = tuple(max(-int(t), 0) for t in w)
            if low in lookup and high in lookup:
                self.order.append((lookup[low], lookup[high]))

    def tighten(self, L, H):
        for _ in range(6):
            for small, big in self.order:
                H[small] = min(H[small], H[big])
                L[big] = max(L[big], L[small])
            for i, cells in self.rows:
                lower = sum(int(L[v]) * k for v, k in cells)
                upper = sum(int(H[v]) * k for v, k in cells)
                L[i] = max(L[i], lower)
                H[i] = min(H[i], upper)
                if L[i] > H[i]:
                    return False
                for v, k in cells:
                    # Subtract the contribution of the other coordinates.
                    ceil = -((upper - int(L[i])) // k) + int(H[v])
                    floor = (int(H[i]) - lower) // k + int(L[v])
                    H[v] = min(H[v], floor)
                    L[v] = max(L[v], ceil)
                    if L[v] > H[v]:
                        return False
        return all(low <= high for low, high in zip(L, H))
