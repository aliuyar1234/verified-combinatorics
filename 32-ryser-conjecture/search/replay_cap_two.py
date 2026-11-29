"""Emit balanced Lean modules replaying the last 75 cap-two roots."""
import argparse
import json
from pathlib import Path

from extra_seeds import count, emit
from mask_certificates import lean_board


def generate(trees, destination):
    base = Path(__file__).resolve().parent
    frontier = json.loads((base / 'frontier.json').read_text())['2']
    remaining = json.loads((base / 'remaining.json').read_text())['2']
    pending = []
    for s in frontier:
        i = s['id']
        if i in remaining:
            tree = json.loads((trees / f'cap2-seed{i}.json').read_text())
            pending.append((count(tree), i, s['rows'], tree))
    batches = [[] for _ in range(12)]
    weights = [0] * len(batches)
    for size, i, rows, tree in sorted(pending, reverse=True):
        batch = weights.index(min(weights))
        batches[batch].append((i, rows, tree))
        weights[batch] += size
    destination.mkdir(parents=True, exist_ok=True)
    for j, batch in enumerate(batches):
        out = ['import RyserConjecture.MaskReplay', 'namespace RyserConjecture.Replay',
               'set_option maxRecDepth 100000', 'set_option maxHeartbeats 0']
        refs = []
        for i, rows, tree in sorted(batch):
            name = f'roundTwoCap2Seed{i}'
            emit(2, rows, tree, out, name, True)
            refs.append(name)
        name = f'roundTwoBatch{j}'
        out.append(f'def {name} : List Board := [' + ','.join(lean_board(b) for _, b, _ in sorted(batch)) + ']')
        proofs = '\n'.join(f'  · exact {ref} (h ▸ M)' for ref in refs)
        out.append(f'theorem {name}_sound (b : Board) (hb : b ∈ {name}) (M : Model 6 2 b) : False := by\n'
                   f'  simp only [{name},List.mem_cons] at hb\n'
                   '  rcases hb with ' + ' | '.join(['h'] * (1 + len(refs))) + '\n' + proofs + '\n  · cases h')
        out.append('end RyserConjecture.Replay')
        (destination / f'Batch{j}.lean').write_text('\n\n'.join(out) + '\n')


if __name__ == '__main__':
    p = argparse.ArgumentParser()
    p.add_argument('trees', type=Path)
    p.add_argument('destination', type=Path)
    args = p.parse_args()
    generate(args.trees, args.destination)
