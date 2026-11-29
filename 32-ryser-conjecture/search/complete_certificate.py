"""Regenerate the complete unrestricted certificate from the two C++ generators."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import gzip
import json
from pathlib import Path
import subprocess

from seed_tree import read_seed

ALPHABET = 'ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/'


def encode(rows, tree, encoded):
    q, children = tree
    sizes = [max(col) + 1 for col in zip(*rows)]
    symbols = [ALPHABET[sum(sizes[:p]) + v] for p, v in q]
    if not 1 <= len(symbols) <= 5:
        raise ValueError(q)
    encoded.extend(symbols + [symbols[-1]] * (5 - len(symbols)))
    for x, subtree in children:
        encode(rows + [x], subtree, encoded)


def generate(directory, jobs, dest):
    directory.mkdir(parents=True, exist_ok=True)
    src = Path(__file__).resolve().parent
    proj, tree = [(directory / n).resolve() for n in ('projection', 'min-tree')]
    for file, exe in [('projection.cpp', proj), ('min_tree.cpp', tree)]:
        subprocess.run(['c++', '-O3', '-std=c++17', src / file, '-o', exe], check=True)
    run = subprocess.run([proj, '6', '4', 'list'], text=True, capture_output=True, check=True)
    boards = [read_seed(line, 6) for line in run.stdout.splitlines() if line.startswith('seed ')]

    def record(task):
        i, rows = task
        entries = [v for row in rows for v in row]
        data = ' '.join(map(str, [i, 4, 100000, 20, *entries]))
        run = subprocess.run([tree], input=data, text=True, capture_output=True, check=True)
        idx, count, proof = run.stdout.split(' ', 2)
        if int(idx) != i or proof.strip() == 'null':
            raise ValueError(f'no tree for seed {i}')
        packed = []
        encode(rows, json.loads(proof), packed)
        if len(packed) != 5 * int(count):
            raise ValueError('incorrect tree size')
        return (''.join(map(str, entries)) + ' ' + ''.join(packed) + '\n').encode('ascii')

    with ThreadPoolExecutor(jobs) as pool:
        raw = b''.join(pool.map(record, enumerate(boards)))
    dest.write_bytes(gzip.compress(raw, compresslevel=9, mtime=0))


if __name__ == '__main__':
    p = argparse.ArgumentParser()
    p.add_argument('work', type=Path)
    p.add_argument('destination', type=Path)
    p.add_argument('--jobs', type=int, default=4)
    args = p.parse_args()
    generate(args.work, args.jobs, args.destination)
