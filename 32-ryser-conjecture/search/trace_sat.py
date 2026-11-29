"""Necessary SAT conditions for extending a fixed seed with no five-cover.

A trace records old labels exactly and forgets the identity of each fresh
label. Incompatible traces cannot coexist. Every five old vertices which
cover the seed force at least one selected trace missing all five.
"""
import argparse
import json
from itertools import combinations
from pathlib import Path

from pysat.solvers import Solver

from forcing import patterns


def indices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def trace_problem(rows, cap):
    traces = patterns(rows, cap)
    sizes = [max(col) + 1 for col in zip(*rows)]
    all_traces = (1 << len(traces)) - 1
    equal = [[0] * (s + 1) for s in sizes]
    for a, row in enumerate(traces):
        for p, v in enumerate(row):
            equal[p][v] |= 1 << a
    incompatible = []
    for row in traces:
        possible = 0
        overlaps = [all_traces] + [0] * (cap + 1)
        for p, v in enumerate(row):
            part = equal[p][v]
            possible |= part
            if v < sizes[p]:
                for t in range(cap + 1, 0, -1):
                    overlaps[t] |= overlaps[t - 1] & part
        incompatible.append((all_traces ^ possible) | overlaps[-1])
    vertices = [(sum(1 << i for i, x in enumerate(rows) if x[p] == v), equal[p][v])
                for p in range(6) for v in range(sizes[p])]
    cuts = set()
    for five in combinations(vertices, 5):
        (a, u), (b, v), (c, w), (d, x), (e, y) = five
        if a | b | c | d | e == (1 << len(rows)) - 1:
            cuts.add(all_traces ^ (u | v | w | x | y))
    return traces, incompatible, sorted(cuts, key=lambda m: (m.bit_count(), m))


def solve(rows, cap, rounds, rejected=()):
    traces, incompatible, cuts = trace_problem(rows, cap)
    with Solver(name='cadical195') as solver:
        for i in rejected:
            solver.add_clause([-1 - i])
        for _ in range(rounds):
            solver.conf_budget(20000)
            status = solver.solve_limited()
            if status is None:
                return 'conflict-limit'
            if not status:
                return 'excluded'
            model = [i - 1 for i in solver.get_model() if i > 0]
            selected = sum(1 << i for i in model)
            violated = [c for c in cuts if not c & selected]
            conflicts = [(a, b) for a in model for b in indices(
                incompatible[a] & selected & ((1 << a) - 1))]
            if not violated and not conflicts:
                return 'relaxation-satisfiable'
            for a, b in conflicts:
                solver.add_clause([-a - 1, -b - 1])
            for c in violated[:64]:
                solver.add_clause([a + 1 for a in indices(c)])
        return 'iteration-limit'


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('cap', type=int)
    parser.add_argument('ids', type=int, nargs='+')
    parser.add_argument('--rounds', type=int, default=300)
    args = parser.parse_args()
    frontier = json.loads(Path(__file__).with_name('frontier.json').read_text())
    for seed in frontier[str(args.cap)]:
        if seed['id'] in args.ids:
            print(args.cap, seed['id'], solve(seed['rows'], args.cap, args.rounds), flush=True)
