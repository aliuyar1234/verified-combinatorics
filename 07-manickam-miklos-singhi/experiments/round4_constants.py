"""Optimize integer reciprocal budgets for the row-wise cyclic certificate."""


def best(multiplicity, reserve):
    candidates = reserve + (multiplicity + 1) // 2
    best_cost = None
    for slot in range(37, 1000):
        # 36 delta + 32 beta < k, including the loss while joining seeds.
        bad = 32 * slot // (slot - 36) + 1
        sides = candidates * (slot + 1)
        windows = multiplicity * (slot + 1) * bad
        entry = (windows * (4 * sides + 49), slot, bad, sides, windows)
        if best_cost is None or entry < best_cost:
            best_cost = entry
    return best_cost


def joint_window_cost(slot):
    multiplicity = 52
    sides = 146 * (slot + 1)
    strong_cuts = multiplicity * (slot + 1)
    weak_cuts = 53
    windows = (2 * strong_cuts + 28 * weak_cuts) * slot // (slot - 36) + 1
    return (4 * sides + 49) * windows, slot, sides, windows


def slot_maxima(k):
    """Count all inverse images of each dimension pair over a full period.

    Each original slot has exactly one possible starting cut for a given
    target start. Reflection changes the first block length from a to k-a.
    """
    from collections import Counter

    clockwise = Counter()
    for i in range(2, k):
        for j in range(1, k):
            if i + j == k:
                continue
            two = [(i, j), (j, k - i)]
            three = [(i, j), (j, k + i // 2 - i), (i // 2, k - j)]
            if i + j < k:
                tail = [(i + j, i // 2), (j + i // 2, k - i - j)] + three
            else:
                tail = [(j, 2 * k - i - j)] + two
            clockwise.update(two + three + two + three + tail)
    both = {key: v + clockwise[k - key[0], key[1]] for key, v in clockwise.items()}
    return max(clockwise.values()), max(both.values())


if __name__ == "__main__":
    for m in (120, 52):
        print(m, best(m, 120))
    print("joint budgets:", min(joint_window_cost(s) for s in range(37, 1000)))
    # Vertex/ray bounds for the inverse-label inequalities give k <= 96
    # as a witness cutoff; the derivation is in RESULTS.md.
    witness_cases = [slot_maxima(k) for k in range(3, 97)]
    maxima = tuple(map(max, zip(*witness_cases)))
    assert maxima == (21, 34)
    print("maxima through the witness cutoff:", maxima)
    for k in (8, 16, 32, 64, 128, 256):
        print(f"k={k} clockwise and combined multiplicities:", slot_maxima(k))
