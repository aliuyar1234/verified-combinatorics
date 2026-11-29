"""Search integer cut allowances and window counts for the Round 5 cyclic covers."""


def optimize(multiplicity, reserve, weak, cutoff, weak_weight=28):
    best = None
    for endpoint in range(5, 201):
        # ceil(reserve / (1/endpoint - 5/cutoff))
        c = ceildiv(reserve * endpoint * cutoff, cutoff - 5 * endpoint)
        for aligned in range(33, 501):
            margin = endpoint * aligned - 4 * aligned - 32 * endpoint
            if margin <= 0:
                continue
            strong = ceildiv(multiplicity * aligned * cutoff, cutoff - 5 * aligned)
            windows = (
                2 * strong + weak_weight * weak
            ) * endpoint * aligned // margin + 1
            entry = (windows * (4 * c + 49), endpoint, aligned, c, strong, windows)
            if best is None or entry < best:
                best = entry
    return best


def ceildiv(a, b):
    return (a + b - 1) // b


def bridge_cost(slot, layers):
    cutoff = 500000
    strong = ceildiv(52 * slot * cutoff, cutoff - 5 * slot)
    candidates = ceildiv(146 * slot * cutoff, cutoff - 5 * slot)
    dirty = (2 * strong + 28 * 53) * slot // (slot - 36)
    blocks = dirty + ceildiv(candidates, layers)
    width = 44 + 2 * layers
    return (
        2 * (2 * width * blocks + 2),
        slot,
        layers,
        candidates,
        strong,
        dirty,
        blocks,
        width,
    )


def selected_cost(slot):
    _, _, _, candidates, strong, dirty, _, width = bridge_cost(slot, 1)
    blocks = dirty + 2 * candidates
    return 2 * width * blocks, slot, candidates, strong, dirty, blocks


def sliding_cost(slot, cutoff=98000):
    """Cost of overlapping 46k test windows, with both seed budgets enforced."""
    multiplicity = 34
    short_failures = 13
    candidate_cost = 60 + multiplicity // 2
    strong = ceildiv(multiplicity * slot * cutoff, cutoff - 5 * slot)
    candidates = ceildiv(candidate_cost * slot * cutoff, cutoff - 5 * slot)
    margin = min(2 * slot - 72, slot - 20)
    dirty = 23 * (2 * strong + 30 * short_failures) * slot // margin
    layers = dirty + 4 * candidates + 88
    return 2 * layers, slot, candidates, strong, dirty, layers


if __name__ == "__main__":
    print("asymmetric long-window estimate:", optimize(52, 146, 53, 1000000))
    print(
        "fixed halves estimate:",
        min(bridge_cost(s, h) for s in range(37, 300) for h in range(1, 50)),
    )
    selected = min(selected_cost(slot) for slot in range(37, 501))
    assert selected == (3382932, 58, 8473, 3018, 19825, 36771)
    print("ordered clean blocks:", selected)
    sliding = min(sliding_cost(slot) for slot in range(37, 501))
    assert sliding == (326512, 52, 4015, 1773, 147108, 163256)
    print("sliding windows with disjoint ends:", sliding)
