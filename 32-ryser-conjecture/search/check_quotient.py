"""Check a shared proof against the independently replayed postorder trees."""
import argparse
from itertools import zip_longest
from pathlib import Path


def tree(words):
    stack = []
    for word in words:
        if word.startswith('@'):
            stack.append((word, []))
            continue
        count = int(word.split(',', 3)[2], 16)
        if count > len(stack):
            raise ValueError('missing children')
        children = []
        if count:
            children = stack[-count:]
            del stack[-count:]
        stack.append((word, children))
    if len(stack) != 1:
        raise ValueError('expected a single tree')
    return stack[0]


def entry(row, part):
    return (row >> (4 * part)) & 15


def check_reference(word, source, owners):
    raw_row, owner, order, parts, encoding, inverse = word[1:].split(',')
    target = owners[int(owner, 16)]
    rows = [int(k, 32) for k in order]
    columns = [(int(parts, 16) >> (3 * p)) & 7 for p in range(6)]
    if (len(source) != len(target) or sorted(rows) != list(range(len(source)))
            or sorted(columns) != list(range(6))):
        raise ValueError('invalid permutation in reference')
    enc, dec = int(encoding, 16), int(inverse, 16)
    for a, b in enumerate(target):
        for p, col in enumerate(columns):
            before = entry(source[rows[a]], col)
            after = entry(b, p)
            if (entry(enc, 16 * p + before) != after or entry(dec, 16 * p + after) != before):
                raise ValueError('invalid label correspondence')
    return int(raw_row, 16)


def verify(original, shared, across_roots):
    owners = {}
    roots = nodes = refs = 0

    def compare(base, short, board):
        nonlocal nodes, refs
        original_word, children = base
        word, kept = short
        incoming = int(original_word.split(',', 1)[0], 16)
        if word.startswith('@'):
            if check_reference(word, board, owners) != incoming:
                raise ValueError('wrong incoming row on reference')
            refs += 1
            return
        body, owner = word.rsplit(',', 1)
        if body != original_word or len(children) != len(kept):
            raise ValueError('forcing instruction differs from original')
        for child, reduced in zip(children, kept):
            row = int(child[0].split(',', 1)[0], 16)
            compare(child, reduced, (row,) + board)
        key = int(owner, 16)
        if key:
            if key in owners:
                raise ValueError('duplicate proof identifier')
            owners[key] = board
        nodes += 1

    with original.open() as a, shared.open() as b:
        for first, second in zip_longest(a, b):
            if first is None or second is None:
                raise ValueError('different root counts')
            header, *raw = first.split()
            other, *data = second.split()
            if header != other or len(header) != 36:
                raise ValueError('different root boards')
            board = tuple(sum(int(header[6 * j + p]) << (4 * p) for p in range(6)) for j in range(6))
            if not across_roots:
                owners.clear()
            compare(tree(raw), tree(data), board)
            roots += 1
    return roots, nodes, refs


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('original', type=Path)
    parser.add_argument('shared', type=Path)
    parser.add_argument('--global', dest='across_roots', action='store_true')
    args = parser.parse_args()
    roots, nodes, refs = verify(args.original, args.shared, args.across_roots)
    print(f'{roots} roots, {nodes} forcing nodes and {refs} verified references')
