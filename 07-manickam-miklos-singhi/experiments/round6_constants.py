"""Local seed and bridge estimates for stride-2k windows."""

from fractions import Fraction
from math import ceil
from round5_constants import ceildiv


def estimate(endpoint, aligned, pair_mass, cutoff=25000):
    row = 1 - Fraction(4, endpoint) - Fraction(16, aligned)
    join = 1 - Fraction(4, endpoint) - Fraction(32, aligned)
    if min(row, join) <= 0:
        return float("inf")

    def population(cost, slot):
        return ceildiv(cost * slot * cutoff, cutoff - 5 * slot)

    strong = population(34, aligned)
    bridge = population(34, endpoint)
    candidates = population(77, endpoint)
    seed = 5 * strong * max(2 / row, 1 / join)
    if pair_mass:
        seed /= 2
    weak = 23 * 13 * max(10 / row, 15 / join)
    return 2 * (int(seed + weak + 4 * bridge) + 4 * candidates + 88)


def directional_certificate(cutoff, endpoint, aligned, weak_row, weak_join, weak_rate):
    def worst_ratio(slot):
        # For each quota, the worst k is the last k before it increases.
        last = (cutoff // slot + 1) * slot - 1
        return Fraction(last, last // slot - 4)

    row = 1 - Fraction(4, endpoint) - Fraction(16, aligned)
    join = 1 - Fraction(4, endpoint) - Fraction(32, aligned)
    paired_scale = ceil(worst_ratio(aligned) / 2)
    endpoint_scale = ceil(worst_ratio(endpoint))
    seed_weight = ceil(max(2 / row, 1 / join) * paired_scale)
    weak_weight = ceil(max(weak_row / row, weak_join / join))
    end_weight = 2 * endpoint_scale
    candidates = ceil(77 * worst_ratio(endpoint))
    # Two copies of the combined mass and one more clockwise copy.
    dirty = int(
        seed_weight * (2 * 34 + 21) + 2 * end_weight * 34 + weak_weight * 23 * weak_rate
    )
    coefficient = 2 * (dirty + 4 * candidates + 88)
    assert 33 * cutoff <= 10 * coefficient
    return (
        (paired_scale, endpoint_scale, seed_weight, weak_weight, end_weight),
        (dirty, candidates, coefficient),
    )


if __name__ == "__main__":
    for pairs in (False, True):
        print(
            pairs,
            min(
                (estimate(a, b, pairs), a, b)
                for a in range(6, 101)
                for b in range(33, 151)
            ),
        )
    # Integer cost certificate using endpoint k/24 and paired-row k/72 quotas.
    # 37*2*(floor(k/72)-4) >= k and 25*(floor(k/24)-4) >= k.
    dirty = (148 * 5 + 50 * 2) * 34 + 40 * 23 * 13
    candidates = ceildiv(77 * 24 * 25000, 25000 - 120)
    print(
        "paired integer certificate",
        dirty,
        candidates,
        2 * (dirty + 4 * candidates + 88),
    )

    for name, parameters, expected_scales, expected_counts in [
        (
            "directional integer certificate",
            (19000, 21, 84, 10, 15, Fraction(12004, 1000)),
            (43, 22, 139, 35, 44),
            (25026, 1626, 63236),
        ),
        (
            "disjoint step charges",
            (14000, 18, 72, 4, 4, Fraction(12005, 1000)),
            (37, 19, 134, 12, 38),
            (17823, 1395, 46982),
        ),
    ]:
        scales, counts = directional_certificate(*parameters)
        assert scales == expected_scales and counts == expected_counts
        print(name, *counts)
