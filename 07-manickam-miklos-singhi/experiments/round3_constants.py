"""Search the integer reciprocal parameters used by the Round 3 linear proof."""
from fractions import Fraction
from math import ceil, floor
from typing import NamedTuple


class Parameters(NamedTuple):
    threshold: int
    deletion_denominator: int
    row_loss_denominator: int
    slot_denominator: int
    bad_cut_denominator: int
    seed_density: Fraction
    candidates_per_side: int
    packed_windows: int


def parameters(deletion, row_loss, slot, bad_cut):
    density = Fraction(5, 8) - Fraction(row_loss, 4 * deletion) - Fraction(2, row_loss)
    effective_slot = slot + 1  # Covers integer rounding and the four boundary columns.
    candidates = 180 * effective_slot
    windows = 120 * effective_slot * bad_cut
    threshold = windows * (4 * candidates + 49)
    return Parameters(threshold, deletion, row_loss, slot, bad_cut, density, candidates, windows)


def search():
    best = parameters(160, 36, 2880, 2400)
    deletion = 1
    while True:
        # Every feasible slot denominator exceeds 12D and every bad-cut
        # denominator exceeds 5D. Their product bound increases with D.
        min_slot = 12 * deletion + 1
        min_bad_cut = 5 * deletion + 1
        cost_per_bad_cut = 120 * (min_slot + 1) * (720 * (min_slot + 1) + 49)
        if cost_per_bad_cut * min_bad_cut >= best.threshold:
            break
        # Positive post-deletion density surplus requires 2L < D.
        choices = range(1, (deletion - 1) // 2 + 1)
        if choices:
            row_loss = min(choices, key=lambda l: Fraction(l, 4 * deletion) + Fraction(2, l))
            surplus = Fraction(1, 4) - Fraction(row_loss, 2 * deletion) - Fraction(4, row_loss)
            if surplus > 0:
                lower = max(min_bad_cut, floor(54 / surplus) + 1)
                upper = (best.threshold - 1) // cost_per_bad_cut
                for bad_cut in range(lower, upper + 1):
                    slot = ceil(Fraction(12 * deletion * bad_cut, bad_cut - 5 * deletion))
                    candidate = parameters(deletion, row_loss, slot, bad_cut)
                    if candidate.threshold < best.threshold:
                        best = candidate
        deletion += 1
    return best


if __name__ == "__main__":
    result = search()
    for key, value in result._asdict().items():
        print(f"{key} = {value}")
