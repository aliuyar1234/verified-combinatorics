"""Re-solve selected nonempty cases from the large-clique sample."""
import json
from pathlib import Path

from hunt import evaluate


def main():
    rows = [json.loads(line) for line in Path(__file__).with_name('round1.jsonl').read_text().splitlines()]
    for k in range(8, 17):
        candidates = [r for r in rows if r['k'] == k and r['groups'] and r['name'] != 'forced_path']
        # Keep both sparse and many-center instances, with near-boundary cases first.
        for subset in ([r for r in candidates if len(r['groups']) < 4],
                       [r for r in candidates if len(r['groups']) >= 4]):
            row = min(subset, key=lambda r: 2*r['nu'][0] - r['tau'][1])
            groups = list(map(tuple, row['groups']))
            print(json.dumps(dict(k=k, groups=groups, **evaluate(k, groups, 4.0))), flush=True)


if __name__ == '__main__':
    main()
