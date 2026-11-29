"""Generate shareable kernel checks from the quotient of the forcing forest."""
import argparse
from dataclasses import dataclass
from pathlib import Path

from mask_certificates import lean_row


@dataclass(slots=True)
class Reference:
    row: int
    owner: int
    selected_rows: int
    parts: int
    encode: int
    decode: int


@dataclass(slots=True)
class QueryNode:
    row: int
    query: int
    steps: int
    program: int
    owner: int
    children: list


def row_values(word):
    return [(word >> (4 * part)) & 15 for part in range(6)]


def board_term(board):
    return '[' + ','.join(lean_row(row) for row in board) + ']'


def decode(tokens):
    stack = []
    for token in tokens:
        if token.startswith('@'):
            row, owner, order, parts, encode, inverse = token[1:].split(',')
            selected = sum(int(c, 32) << (5 * j) for j, c in enumerate(order))
            stack.append(Reference(int(row, 16), int(owner, 16), selected,
                                   int(parts, 16), int(encode, 16), int(inverse, 16)))
            continue

        row, query, count, steps, program, owner = (int(t, 16) for t in token.split(','))
        if (not 0 <= row < 1 << 24 or not 0 <= query < 1 << 35
                or not 0 <= count <= len(stack) or count >= 256
                or not 0 <= steps < 1 << 20 or program < 0 or program.bit_length() > 8 * steps):
            raise ValueError('forcing instruction does not fit its fields')
        children = []
        if count:
            children = stack[-count:]
            del stack[-count:]
        stack.append(QueryNode(row, query, steps, program, owner, children))
    if len(stack) != 1 or not isinstance(stack[0], QueryNode):
        raise ValueError('expected a forcing query at the root')
    return stack[0]


def prove(root_id, board, tree, declarations, chunk=48):
    owners = {}
    sequence = 0

    def name():
        nonlocal sequence
        sequence += 1
        return f'root{root_id}p{sequence}'

    def walk(node, current, root=False):
        if isinstance(node, Reference):
            local = name()
            declarations.append(
                f'private theorem {local} : Model 6 4 {board_term(current)} → False :=\n'
                f'  embedding_sound _ _ 0x{node.selected_rows:x} 0x{node.parts:x} '
                f'0x{node.encode:x} 0x{node.decode:x} (by decide +kernel) {owners[node.owner]}'
            )
            return [(local, node.row)]

        # Establish the owners in traversal order. The Lean decoder uses a
        # stack, so its child programs go into the packed integer in reverse.
        streams = [walk(child, [row_values(child.row)] + current) for child in node.children]
        instructions = [word for stream in reversed(streams) for word in stream]
        value = (node.row | (node.query << 24) | (len(node.children) << 59)
                 | (node.steps << 68) | (node.program << 88))
        instructions.append((value, 88 + 8 * node.steps))
        if not root and not node.owner and len(instructions) < chunk:
            return instructions

        local = name()
        references = []
        code = position = 0
        for value, width in instructions:
            if isinstance(value, str):
                # References carry a theorem name and the incoming row.
                word = (1 << 67) | (len(references) << 24) | width
                references.append('.known _ ' + value)
                width = 68
            else:
                word = value
            code |= word << position
            position += width
        declarations.append(
            f'private theorem {local} : Model 6 4 {board_term(current)} → False :=\n'
            f'  Domains.domainPacked_sound 32 {len(instructions)} 0x{code:x} _ '
            f'[{",".join(references)}] (by decide +kernel)'
        )
        if node.owner:
            owners[node.owner] = local
        return local if root else [(local, node.row)]

    return walk(tree, board, root=True)


def write_batch(destination, index, roots, declarations):
    imports = ['import RyserConjecture.DomainReplay', 'import RyserConjecture.BoardEmbedding',
               'import RyserConjecture.RootReplay']
    if index >= 8:
        imports.append(f'import RyserConjecture.QuotientRoots.Batch{index - 8}')
    source = ['\n'.join(imports), 'namespace RyserConjecture.Replay',
              'set_option maxRecDepth 100000', 'set_option maxHeartbeats 0', *declarations]
    blocks = (len(roots) + 31) // 32
    for j in range(blocks):
        group = roots[32 * j:32 * (j + 1)]
        cases = [f'private def block{j} : Nat → ExcludedRoot 4']
        cases.extend(f'  | {k} => ⟨_,{proof}⟩' for k, proof in enumerate(group[:-1]))
        cases.append(f'  | _ => ⟨_,{group[-1]}⟩')
        source.append('\n'.join(cases))
    cases = ['private def blockAt : Nat → Nat → ExcludedRoot 4']
    cases.extend(f'  | {j} => block{j}' for j in range(blocks - 1))
    cases.append(f'  | _ => block{blocks - 1}')
    source.extend(['\n'.join(cases),
                   f'def quotientBatch{index} (i : Nat) : ExcludedRoot 4 := blockAt (i/32) (i%32)',
                   'end RyserConjecture.Replay'])
    (destination / f'Batch{index}.lean').write_text('\n\n'.join(source) + '\n')


def generate(src, dest, budget, start=0, end=5919):
    if not 0 <= start < end <= 5919 or budget <= 0:
        raise ValueError('expected a nonempty catalog range and a positive batch budget')
    dest.mkdir(parents=True, exist_ok=True)
    starts = []
    roots, declarations = [], []
    used, seen = 0, start
    with src.open() as records:
        for i, line in enumerate(records):
            if i < start:
                continue
            if i == end:
                break
            if used >= budget:
                write_batch(dest, len(starts) - 1, roots, declarations)
                roots, declarations, used = [], [], 0
            if not roots:
                starts.append(i)
            header, *nodes = line.split()
            if len(header) != 36 or any(c not in '012345' for c in header):
                raise ValueError(f'invalid header for root {i}')
            board = [[int(v) for v in header[j:j + 6]] for j in range(0, 36, 6)]
            roots.append(prove(i, board, decode(nodes), declarations))
            used += len(nodes)
            seen = i + 1
    if seen != end:
        raise ValueError('certificate ended before the requested range')
    write_batch(dest, len(starts) - 1, roots, declarations)

    def lookup(a, b):
        if a + 1 == b:
            return f'quotientBatch{a} (i-{starts[a]})'
        middle = (a + b) // 2
        return f'(if i < {starts[middle]} then {lookup(a, middle)} else {lookup(middle, b)})'

    count = len(starts)
    imports = [f'import RyserConjecture.QuotientRoots.Batch{j}' for j in range(max(0, count - 8), count)]
    source = ['\n'.join(imports), 'namespace RyserConjecture.Replay',
              'def unrestrictedRoot (i : Nat) : ExcludedRoot 4 := ' + lookup(0, count),
              'end RyserConjecture.Replay']
    (dest / 'Lookup.lean').write_text('\n\n'.join(source) + '\n')
    print('batches', count)


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('source', type=Path)
    parser.add_argument('destination', type=Path)
    parser.add_argument('--budget', type=int, default=3500)
    parser.add_argument('--start', type=int, default=0)
    parser.add_argument('--end', type=int, default=5919)
    args = parser.parse_args()
    generate(args.source, args.destination, args.budget, args.start, args.end)
