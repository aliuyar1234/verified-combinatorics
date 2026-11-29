"""Generate the rank-six forcing trees and independently validate their coverage."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import subprocess



def validate(rows, cap, tree):
    q, kids = tree
    if len(q) > 5 or any(p not in range(6) or not 0 <= v <= max(x[p] for x in rows)
                        for p, v in q):
        raise ValueError('invalid query')
    if not all(any(x[p] == v for p, v in q) for x in rows):
        raise ValueError('query misses an existing edge')
    # Generate each coordinate directly from the query-restricted domain.
    # Accumulate, for each old edge, the number of already matching parts.
    sizes = [max(col) + 1 for col in zip(*rows)]
    domains = [[v for v in range(s + 1) if [p, v] not in q] for p, s in enumerate(sizes)]
    eq = [{v: sum(1 << i for i, x in enumerate(rows) if x[p] == v) for v in dom}
          for p, dom in enumerate(domains)]
    full = (1 << len(rows)) - 1
    future = [0] * 7
    for p in reversed(range(6)):
        future[p] = future[p + 1]
        for mask in eq[p].values():
            future[p] |= mask

    def extend(p, counts, xs):
        if p == 6:
            yield tuple(xs)
            return
        for v, hit in eq[p].items():
            if counts[cap] & hit or (counts[1] | hit | future[p + 1]) != full:
                continue
            after = [full] + [counts[t] | (counts[t - 1] & hit) for t in range(1, cap + 1)]
            yield from extend(p + 1, after, xs + [v])

    expected = set(extend(0, [full] + [0] * cap, []))
    if expected != {tuple(x) for x, _ in kids}:
        raise ValueError('incomplete children')
    return 1 + sum(validate(rows + [x], cap, child) for x, child in kids)


def generate(work, jobs):
    src = Path(__file__).parent
    work.mkdir(parents=True, exist_ok=True)
    exe = (work / 'min-tree').resolve()
    subprocess.run(['c++', '-std=c++17', '-O3', str(src / 'min_tree.cpp'), '-o', exe], check=True)
    frontier = json.loads((src / 'frontier.json').read_text())
    initial = json.loads((src / 'remaining.json').read_text())

    def solve(task):
        k, seed = task
        i, rows = seed['id'], seed['rows']
        data = ' '.join(map(str, [i, k, 100000, 20] + sum(rows, [])))
        answer = subprocess.run([exe], input=data, text=True, capture_output=True, check=True)
        identity, nodes, proof = answer.stdout.strip().split(' ', 2)
        if int(identity) != i or proof == 'null':
            raise RuntimeError(f'no proof at cap {k}, seed {i}')
        (work / f'cap{k}-seed{i}.json').write_text(proof + '\n')
        return k, i, int(nodes)

    tasks = [(k, s) for k in (2, 3, 4) for s in frontier[str(k)] if s['id'] in initial[str(k)]]
    with ThreadPoolExecutor(jobs) as pool:
        for k, i, nodes in pool.map(solve, tasks):
            print(k, i, nodes, flush=True)


def open_headers(src, cap):
    remaining = set(json.loads((src / 'remaining.json').read_text())[str(cap)])
    boards = json.loads((src / 'frontier.json').read_text())[str(cap)]
    headers = {seed['id']: ''.join(str(v) for row in seed['rows'] for v in row)
               for seed in boards if seed['id'] in remaining}
    if len(headers) != len(remaining):
        raise ValueError('missing round-one survivor')
    return headers


def experiment(work, records, pair):
    src = Path(__file__).parent
    work.mkdir(parents=True, exist_ok=True)
    program = 'pair_projection' if pair else 'cascade_seeds'
    executable = (work / program).resolve()
    subprocess.run(['c++', '-std=c++17', '-O3', str(src / (program + '.cpp')),
                    '-o', executable], check=True)
    if not pair:
        headers = open_headers(src, 4).values()
        subprocess.run([executable, records], input='\n'.join(headers), text=True, check=True)
        return
    with records.open() as lines:
        hardest = max(lines, key=len).split()[0]
    for cap, seed in [(2, open_headers(src, 2)[0]), (4, hardest)]:
        headers = list(open_headers(src, cap).values())
        if seed not in headers:
            raise ValueError('test seed already excluded')
        print(f'cap {cap}, board {seed}', flush=True)
        data = [str(len(headers)), *headers, str(cap), ' '.join(seed)]
        subprocess.run([executable, records], input='\n'.join(data), text=True, check=True)


if __name__ == '__main__':
    p = argparse.ArgumentParser()
    p.add_argument('directory', type=Path)
    p.add_argument('--jobs', type=int, default=4)
    action = p.add_mutually_exclusive_group()
    action.add_argument('--validate', nargs=2, metavar=('CAP', 'ID'), type=int)
    action.add_argument('--cascade', type=Path, metavar='POSTORDER',
                        help='reuse closed seeds across all fifteen pairs of parts')
    action.add_argument('--pair-probe', type=Path, metavar='RAW_CERTIFICATE',
                        help='count surviving single-edge and two-edge responses on two hard roots')
    args = p.parse_args()
    if args.cascade:
        experiment(args.directory, args.cascade, False)
    elif args.pair_probe:
        experiment(args.directory, args.pair_probe, True)
    elif args.validate:
        k, i = args.validate
        frontier = json.loads(Path(__file__).with_name('frontier.json').read_text())
        seed = next(s for s in frontier[str(k)] if s['id'] == i)
        tree = json.loads((args.directory / f'cap{k}-seed{i}.json').read_text())
        print(validate(seed['rows'], k, tree))
    else:
        generate(args.directory, args.jobs)
