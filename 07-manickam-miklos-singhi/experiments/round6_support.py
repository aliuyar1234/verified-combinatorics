"""Replay a Round 6 support certificate using integer arithmetic."""
import argparse
import json
from functools import lru_cache
from itertools import combinations, product
from math import comb, prod
from pathlib import Path

import numpy as np


def require(condition, message):
    if not condition:
        raise ValueError(message)


def count(n, k):
    return comb(n, k) if 0 <= k <= n else 0


def natural(x):
    return type(x) is int and x >= 0


def verify_claims(design):
    n, p, scale = (design[x] for x in ('n', 'p', 'scale'))
    q = n - p
    require(all(natural(z) for z in (n, p, scale)) and 0 < p < n and n >= 8 and scale > 0,
            'invalid pool sizes or scale')
    sizes, widths = design['sizes'], design['physical']
    require(len(sizes) == len(widths) == 4 and all(natural(z) for z in sizes + widths),
            'invalid grouping')
    require(widths[0] * sizes[0] + widths[1] * sizes[1] == p
            and widths[2] * sizes[2] + widths[3] * sizes[3] == q, 'groups do not partition both pools')
    mass = [count(p, i) * count(q, 8 - i) for i in range(9)]
    charged = [0] * 9
    reserved_capacity = [0] * 9
    lower = design['goal']
    require(natural(lower), 'invalid local threshold')
    for shape, weight in design['types']:
        require(len(shape) == 4 and all(natural(z) and z <= a for z, a in zip(shape, sizes))
                and natural(weight), 'invalid box')
        s = widths[0] * shape[0] + widths[1] * shape[1]
        require(s + widths[2] * shape[2] + widths[3] * shape[3] == 8, 'wrong subset size')
        charged[s] += weight * prod(comb(a, b) for a, b in zip(sizes, shape))
    floors = design.get('credits', [])
    require(len({entry[0] for entry in floors}) == len(floors), 'duplicate layer floor')
    for s, reserve, floor, rounds, low, high, need in floors:
        require(natural(s) and s <= 8 and all(natural(x) for x in (floor, reserve, rounds, low, high, need)),
                'invalid layer floor')
        reserved_capacity[s] += reserve
        t = 8 - s
        if floor and t == 0:
            require(floor <= count(p, s), 'incorrect positive-only floor')
        elif floor:
            require(0 < rounds and 0 <= need <= rounds and high + need <= low + 1
                    and rounds * (floor - 1) < need * mass[s] and s <= p and t <= q
                    and low <= rounds * s // p and (rounds * t + q - 1) // q <= high,
                    'incorrect cyclic degree or layer floor')
        lower += reserve * floor
        charged[s] += reserve * mass[s]

    def reserve_layers(layers, multiplicities, copies, reserved):
        require(len(layers) == len(multiplicities) == len(reserved) and len(set(layers)) == len(layers),
                'inconsistent layer list')
        require(natural(copies), 'negative multiplicity')
        for s, r, capacity in zip(layers, multiplicities, reserved):
            require(natural(s) and s <= 8 and natural(r) and natural(capacity)
                    and copies * r <= capacity * mass[s], 'overstated layer reservation')
            reserved_capacity[s] += capacity
            charged[s] += capacity * mass[s]
    for layers, repeat, need, copies, reserved in design.get('bundles', []):
        reserve_layers(layers, repeat, copies, reserved)
        length = sum(repeat)
        used = sum(s * r for s, r in zip(layers, repeat))
        require(all(r == 0 or (s <= p and 8 - s <= q) for s, r in zip(layers, repeat)), 'oversized window')
        require(0 <= need <= length and (8 * length - used + q - 1) // q + need <= used // p + 1,
                'mixed windows have insufficient degree')
        lower += copies * need
    for width, profile, layers, repeat, need, copies, reserved in design.get('blocks', []):
        require(width in (2, 4) and len(profile) == width + 1 and all(natural(x) for x in profile),
                'invalid block profile')
        m = sum(profile)
        r = 8 // width
        require(sum(i * x for i, x in enumerate(profile)) == p and m * width <= n,
                'blocks must contain every positive entry')
        require(m >= r and (m % r == 0 or m >= (6 if r == 2 else 16))
                and need == comb(m - 1, r - 1), 'available smaller MMS theorem does not apply')
        actual = [0] * 9
        for ks in product(*(range(min(r, x) + 1) for x in profile)):
            if sum(ks) == r:
                actual[sum(i * x for i, x in enumerate(ks))] += prod(comb(a, b) for a, b in zip(profile, ks))
        require([actual[i] for i in layers] == repeat and sum(repeat) == comb(m, r),
                'block multiplicities do not match independent enumeration')
        reserve_layers(layers, repeat, copies, reserved)
        lower += copies * need
    require(all(a <= scale for a in reserved_capacity), 'layer reservations exceed the total scale')
    require(all(a <= scale * m for a, m in zip(charged, mass)), 'layer capacity exceeded')
    require(lower >= scale * comb(n - 1, 7), 'certified total falls below the MMS threshold')


def verify_tree(design, tree):
    if tree is None:
        require(design['goal'] == 0, 'missing sign tree')
        return [0, 0, 0]
    dims = design['sizes']
    layers, rows, weights = [], [], []
    for shape, weight in design['types']:
        start = len(rows)
        for box in product(*(combinations(range(m), k) for m, k in zip(dims, shape))):
            pos = [(sum(x < j for x in inds), j) for m, inds in zip(dims[:2], box[:2])
                   for j in range(1, m + 1)]
            neg = [(sum(x >= m - j for x in inds), j) for m, inds in zip(dims[2:], box[2:])
                   for j in range(1, m + 1)]
            rows.append([a * j - b * i for a, i in pos for b, j in neg])
        layers.append((start, len(rows)))
        weights.append(weight)
    matrix = np.array(rows, dtype=np.int64)
    nrows = len(rows)
    require(nrows > 0, 'empty nontrivial sign model')
    @lru_cache(None)
    def rectangles(i):
        present = np.all(matrix >= matrix[i], axis=1)
        return tuple(int.from_bytes(np.packbits(present[a:b], bitorder='little').tobytes(), 'little')
                     for a, b in layers)
    def merge(a, b):
        return tuple(x | y for x, y in zip(a, b))
    def score(bits):
        return sum(x.bit_count() * w for x, w in zip(bits, weights))
    stats = [0, 0, 0]
    def visit(node, pos, neg, bits):
        stats[0] += 1
        if node[0] == 'split':
            _, i, left, right = node
            require(natural(i) and i < nrows, 'unknown pivot')
            visit(left, pos | {i}, neg, merge(bits, rectangles(i)))
            visit(right, pos, neg | {i}, bits)
            return
        require(node[0] == 'leaf' and len(node) == 3, 'unknown node type')
        ns, ps = node[1:]
        stats[1] += 1
        stats[2] += len(ns) + len(ps)
        require(all(natural(i) and i < nrows and natural(w) for i, w in ns + ps)
                and any(w > 0 for _, w in ns), 'leaf lacks a strict negative inequality')
        require(all(i in pos for i, _ in ps), 'leaf uses an unavailable positive row')
        require(all(i in neg or score(merge(bits, rectangles(i))) >= design['goal'] for i, _ in ns),
                'leaf uses an unforced negative row')
        net = [0] * len(rows[0])
        for sign, chosen in ((1, ns), (-1, ps)):
            for i, w in chosen:
                for j, v in enumerate(rows[i]):
                    net[j] += sign * w * v
        require(all(z >= 0 for z in net), 'dual coefficient is negative')
    visit(tree, set(), set(), (0,) * len(layers))
    return stats


def replay(data):
    d = data['design']
    verify_claims(d)
    stats = verify_tree(d, data['tree'])
    require(stats == data['stats'], 'tree statistics do not match')
    print(f'size {d["n"]}, {d["p"]} positive entries, {stats[0]} nodes, {stats[1]} leaves, {stats[2]} rows')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('certificate', type=Path, nargs='+')
    for source in parser.parse_args().certificate:
        data = json.loads(source.read_text())
        certificates = data if isinstance(data, list) else [data]
        for certificate in certificates:
            replay(certificate)
