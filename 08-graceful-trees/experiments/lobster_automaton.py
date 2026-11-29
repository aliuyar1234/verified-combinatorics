"""Exact rank-graft automata for capped lobster words, plus Lean tile generation.

Run with Python 3.10+ and a C++17 compiler. For --verify-subcubic, extract
lean/subcubic_lobster_rules.json from Zenodo record 23932907. A symbol () is a
bare spine vertex. Each integer in a symbol counts the leaves of one side head.
An ordinary start block includes the left cap. A finish block includes the
right cap. Port zero can also append a right cap using pendant extension.
"""
import argparse
import hashlib
import json
from collections import deque
from functools import lru_cache
from itertools import combinations_with_replacement, permutations, product
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory


def alphabet(degree):
    return [s for k in range(degree - 1)
            for s in combinations_with_replacement(range(degree), k)]


def tree(word, start=False, finish=False):
    parents = [max(0, i - 1) for i in range(len(word))]
    for i, symbol in enumerate(word):
        for k in symbol:
            head = len(parents)
            parents.extend([i] + [head] * k)
    if start:
        parents.append(0)
    if finish:
        parents.append(len(word) - 1)
    colour = [1]
    for p in parents[1:]:
        colour.append(1 - colour[p])
    return parents, colour


class Automaton:
    def __init__(self, solver, symbols, width, ranks):
        self.solver, self.symbols = solver, symbols
        self.width, self.ranks = width, ranks

    @lru_cache(None)
    def witness(self, word, src, dst):
        start, finish = src == -1, dst == -2
        parent, colour = tree(word, start, finish)
        n, end = len(parent), len(word) - 1
        cut = -1 if start else colour.count(0)
        fixed = [-1] * n
        if not start:
            fixed[0] = cut + src
        if not finish:
            # In an ordinary seed, complementation puts the port at dst.
            x = dst if start or not colour[end] else n - 1 - dst
            if x < 0 or (not start and ((x >= cut) != bool(colour[end]))):
                return None
            if end == 0 and not start and x != fixed[0]:
                return None
            fixed[end] = x
        data = [n, cut, *(v for row in zip(parent, colour, fixed) for v in row)]
        self.solver.stdin.write(' '.join(map(str, data)) + '\n')
        self.solver.stdin.flush()
        result = self.solver.stdout.readline().strip()
        if result == '-':
            return None
        labels = tuple(map(int, result.split()))
        assert sorted(labels) == list(range(n))
        assert sorted(abs(labels[i] - labels[parent[i]]) for i in range(1, n)) == list(range(1, n))
        assert all(x == -1 or x == y for x, y in zip(fixed, labels))
        assert start or all((y >= cut) == bool(c) for y, c in zip(labels, colour))
        return labels

    @lru_cache(None)
    def outputs(self, word, src):
        return frozenset(dst for dst in (-2, *range(self.ranks + 1))
                         if self.witness(word, src, dst) is not None)

    def initial(self):
        return ((), (frozenset({-1}),))

    def advance(self, state, letter):
        recent, history = state
        tail = recent + (letter,)
        out = set()
        for k, ports in enumerate(history, 1):
            for src in ports:
                out.update(self.outputs(tail[-k:], src))
        next_state = (tail[1-self.width:] if self.width > 1 else (),
                      (frozenset(out - {-2}),) + history[:self.width-1])
        return next_state, -2 in out or 0 in out

    def shortest_miss(self):
        # The history retains every possible start of the next block.
        initial = self.initial()
        layers = deque([(initial, ())])
        seen = {initial}
        while layers:
            state, prefix = layers.popleft()
            for letter in self.symbols:
                next_state, accepted = self.advance(state, letter)
                word = prefix + (letter,)
                if not accepted:
                    return word
                if next_state not in seen:
                    layers.append((next_state, word))
                    seen.add(next_state)
        return None


def periodic(a, period):
    """Exact eventual behaviour at period boundaries (cycle starts after pre)."""
    state = a.initial()
    seen, answers = {}, []
    while state not in seen:
        seen[state] = len(answers)
        for letter in period:
            state, accepted = a.advance(state, letter)
        answers.append(accepted)
    pre = seen[state]
    return answers[:pre], answers[pre:]


def lean_table(a):
    """Each chunk is reduced by Lean's kernel independently."""
    chunks = []
    for first in a.symbols:
        rows = []
        for word in [(first,), *((first, x) for x in a.symbols)]:
            p, c = tree(word)
            for src, dst in product(range(a.ranks + 1), repeat=2):
                f = a.witness(word, src, dst)
                if f is None:
                    continue
                # Step keeps the exit in the low band.
                if c[len(word) - 1]:
                    cut = sum(c) - 1
                    f = tuple(len(p) - 1 - x for x in f)
                else:
                    cut = c.count(0) - 1
                w = [list(x) for x in word]
                rows.append(f'  ⟨{w}, {src}, {dst}, {cut}, {list(f)}⟩')
        # Two identical decorations separated by two bare vertices give a
        # zero-to-zero block, including for the exceptional pair of head sizes 2,3.
        word = (first, (), (), first)
        f = a.witness(word, 0, 0)
        assert f is not None
        _, c = tree(word)
        rows.append(f'  ⟨{[list(x) for x in word]}, 0, 0, {c.count(0)-1}, {list(f)}⟩')
        chunks.append(rows)
    print('import GracefulTrees.LobsterAutomaton\n')
    print('-- Generated by experiments/lobster_automaton.py --degree 4 --ranks 3 --lean-table')
    print('namespace GracefulTrees.Lobster\n')
    print('set_option maxHeartbeats 0\nset_option maxRecDepth 100000\n')
    for i, rows in enumerate(chunks):
        print(f'private def rows{i} : List Row := [\n' + ',\n'.join(rows) + ']\n')
        print(f'private theorem valid{i} : rows{i}.all (fun r => decide r.Valid) = true := by decide +kernel\n')
    print('def fourRows : List Row := ' + ' ++ '.join(f'rows{i}' for i in range(len(chunks))))
    print('\ntheorem fourRows_valid {r : Row} (h : r ∈ fourRows) : r.Valid := by')
    print('  have allRows : fourRows.all (fun row => decide row.Valid) = true := by')
    print('    simp only [fourRows, List.all_append, ' + ', '.join(f'valid{i}' for i in range(len(chunks))) + ', Bool.and_self]')
    print('  exact of_decide_eq_true (List.all_eq_true.mp allRows r h)\n')
    print('end GracefulTrees.Lobster')


def cross_check(a):
    """Enumerate all label permutations on small trees, without symmetry pruning."""
    comparisons = 0
    for k in (1, 2):
        for w in product(a.symbols, repeat=k):
            for seed, final in product((False, True), repeat=2):
                parent, high = tree(w, seed, final)
                n = len(parent)
                if n > 7:
                    continue
                cut = high.count(0)
                valid = set()
                for f in permutations(range(n)):
                    if not seed and any((x >= cut) != bool(h) for x, h in zip(f, high)):
                        continue
                    if len({abs(f[i] - f[parent[i]]) for i in range(1, n)}) != n - 1:
                        continue
                    src = -1 if seed else f[0] - cut
                    x = f[k-1]
                    if final:
                        valid.add((src, -2))
                    elif seed:
                        valid.update(((src, x), (src, n-1-x)))
                    else:
                        valid.add((src, n-1-x if high[k-1] else x))
                for r in ([-1] if seed else range(n)):
                    for t in ([-2] if final else range(n)):
                        found = a.witness(w, r, t) is not None
                        assert found == ((r,t) in valid), (w,r,t,found)
                        comparisons += 1
    print(f'{comparisons} port queries agree with exhaustive permutations (order <= 7)')


def verify_subcubic(path):
    """Replay Younso's published table, independently of the original solver."""
    data = path.read_bytes()
    digest = hashlib.sha256(data).hexdigest()
    if digest != 'f1e26f8a0944ee8de9fd40fdce9310c2360d3ff7d31236737d1a10dc4403e1d7':
        raise ValueError('unexpected subcubic rule-table digest')
    rows = json.loads(data)
    symbols = alphabet(3)
    tables = [bytearray(32 * 4**k) for k in range(1, 7)]
    for src, letters, dst, ranks in rows:
        digits = ['0LPC'.index(c) for c in letters]
        assert 1 <= len(digits) <= 6 and src in (-1, 0, 1, 2, 3) and dst in (-2, 0, 1, 2, 3)
        parent, high = tree(tuple(symbols[i] for i in digits), src == -1, dst == -2)
        n, exit_vertex = len(parent), len(letters) - 1
        assert len(ranks) == n
        cut = high.count(0)
        labels = ranks if src == -1 else [
            cut + x if h else cut - 1 - x for h, x in zip(high, ranks)]
        assert sorted(labels) == list(range(n))
        assert sorted(abs(labels[i]-labels[parent[i]]) for i in range(1, n)) == list(range(1,n))
        if src >= 0:
            assert labels[0] == cut + src
            assert all((x >= cut) == bool(h) for x, h in zip(labels, high))
        if dst >= 0:
            x = labels[exit_vertex]
            if src == -1:
                assert x == dst or n - 1 - x == dst
            else:
                assert (n - 1 - x if high[exit_vertex] else x) == dst
        code = 0
        for i in digits:
            code = 4 * code + i
        base = code * 32
        bit = 1 << (4 if src == -1 else src)
        output = 1 << (5 if dst == -2 else dst)
        for mask in range(32):
            if mask & bit:
                tables[len(digits)-1][base + mask] |= output

    # Six 5-bit port sets, most recent first, and five 2-bit letters.
    # A missing history slot has mask zero, so padding never enables a row.
    initial = (1 << 4) << 10
    queue, seen = deque([initial]), {initial}
    while queue:
        state = queue.popleft()
        history, suffix = state >> 10, state & 1023
        for letter in range(4):
            tail = 4 * suffix + letter
            out = 0
            for j, table in enumerate(tables):
                offset = (tail & ((4 << (2*j))-1)) << 5
                out |= table[offset + ((history >> (5*j)) & 31)]
            if not out & 33:
                raise ValueError('reachable nonaccepting transition')
            new_history = ((history << 5) | (out & 15)) & ((1 << 30)-1)
            child = (new_history << 10) | (tail & 1023)
            if child not in seen:
                seen.add(child)
                queue.append(child)
    print(f'{len(rows)} locally verified rows; {len(seen)} reachable windows; '
          f'{len(seen)*4} accepting transitions')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--degree', type=int, choices=[3, 4], default=3)
    parser.add_argument('--width', type=int, default=2)
    parser.add_argument('--ranks', type=int, default=6, help='maximum port rank')
    parser.add_argument('--tiles', action='store_true')
    parser.add_argument('--cross-check', action='store_true')
    parser.add_argument('--symbols', nargs='+', type=int, metavar='INDEX',
                        help='indices of the subalphabet to test in the standard enumeration')
    parser.add_argument('--period', nargs='+', type=int, metavar='INDEX',
                        help='test all powers of a period given by standard symbol indices')
    parser.add_argument('--lean-table', action='store_true')
    parser.add_argument('--verify-subcubic', type=Path, metavar='JSON',
                        help='verify the published 6,104-rule supplement and its language')
    args = parser.parse_args()
    if not __debug__:
        parser.error('certificate validation requires Python assertions')
    if args.verify_subcubic:
        verify_subcubic(args.verify_subcubic)
        return
    if args.width < 1 or args.ranks < 0:
        parser.error('width must be positive and ranks nonnegative')
    with TemporaryDirectory(dir=Path(__file__).resolve().parent) as tmp:
        binary = Path(tmp) / 'block'
        subprocess.run(['clang++', '-std=c++17', '-O3', Path(__file__).with_name('lobster_block.cpp'),
                        '-o', binary], check=True)
        with subprocess.Popen([binary], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True) as solver:
            try:
                full = alphabet(args.degree)
                if any(i < 0 or i >= len(full) for i in (args.symbols or []) + (args.period or [])):
                    parser.error('symbol index outside the degree alphabet')
                symbols = full if args.symbols is None else [full[i] for i in args.symbols]
                a = Automaton(solver, symbols, args.width, args.ranks)
                if args.lean_table:
                    if (args.degree, args.ranks) != (4, 3) or args.symbols is not None:
                        parser.error("the Lean table uses degree 4 and ranks 0 to 3")
                    lean_table(a)
                elif args.cross_check:
                    cross_check(a)
                elif args.period:
                    word = tuple(full[i] for i in args.period)
                    print('period:', word)
                    print('transient, repeating:', periodic(a, word))
                elif args.tiles:
                    for k in (1, 2):
                        for word in product(a.symbols, repeat=k):
                            f = a.witness(word, 0, 0)
                            if f is not None:
                                print(word, f)
                else:
                    print('shortest uncovered word:', a.shortest_miss())
            finally:
                solver.stdin.close()


if __name__ == '__main__':
    main()
