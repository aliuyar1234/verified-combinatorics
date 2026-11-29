"""Complete disjoint branches of an MMS certificate on several local CPU cores."""

import argparse
import hashlib
import json
from multiprocessing import get_context
import sqlite3
import struct
import sys
from time import monotonic

from round6_regions import write_closed_regions
from round6_small import LatticeSearch, TARGET


def key_for(pos, neg):
    path = pos + (-1,) + neg
    return hashlib.blake2b(
        struct.pack(f"={len(path)}i", *path), digest_size=20
    ).digest()


def pending_from(database):
    with sqlite3.connect(database, timeout=120) as db:
        db.execute("pragma journal_mode=WAL")
        db.execute(
            "create table if not exists nodes (key blob primary key, result text not null)"
        )
        data = dict(db.execute("select key,result from nodes"))
    pending = []

    def walk(pos, neg):
        record = data.get(key_for(pos, neg))
        if record is None:
            pending.append((pos, neg))
            return
        node = json.loads(record)
        if node[0] == "split":
            j = node[1]
            walk(pos, neg + (j,))
            walk(pos + (j,), neg)

    walk((), ())
    return pending, len(data)


def open_branches(n, k):
    return pending_from(TARGET / f"search-{n}-{k}.sqlite")


_db = None
_decision = None


def initialize(n, k):
    global _db, _decision
    search = LatticeSearch(n, k)
    # Solves happen outside write transactions; readers can replay concurrently.
    _db = search.db
    _db.isolation_level = None

    def decide_branch(pos, neg, key):
        return search.branch(
            pos, neg, random_seed=int.from_bytes(key[:7], "little"), progress=False
        )

    _decision = decide_branch
    sys.setrecursionlimit(10000)


def initialize_groups(design, warm_pivots):
    from round6_groups import GroupSearch

    global _db, _decision
    search = GroupSearch(design, warm_pivots=warm_pivots)
    _db = sqlite3.connect(
        design.work_prefix.with_suffix(".sqlite"), timeout=120, isolation_level=None
    )

    def decide_branch(pos, neg, _key):
        return search.branch(pos, neg, search.positive_masks(pos))

    _decision = decide_branch


def explore_chunk(task):
    pos, neg, allowance = task
    stack = [(pos, neg)]
    processed = 0
    start = monotonic()
    while stack and processed < allowance:
        positive, negative = stack.pop()
        key = key_for(positive, negative)
        record = _db.execute("select result from nodes where key=?", (key,)).fetchone()
        if record is None:
            # The key fixes the pivot sampling, independently of how workers
            # are allocated. The dual at every closed branch is still exact.
            node = _decision(positive, negative, key)
            result = json.dumps(node)
            inserted = _db.execute(
                "insert or ignore into nodes values (?,?)", (key, result)
            )
            if not inserted.rowcount:
                result = _db.execute(
                    "select result from nodes where key=?", (key,)
                ).fetchone()[0]
                node = json.loads(result)
            processed += 1
        else:
            node = json.loads(record[0])
        if node[0] == "split":
            j = node[1]
            stack.append((positive + (j,), negative))
            stack.append((positive, negative + (j,)))
    return stack, processed, monotonic() - start


def run_workers(workers, allowance, label, state, initializer, initargs):
    from concurrent.futures import FIRST_COMPLETED, ProcessPoolExecutor, wait

    if workers <= 0 or allowance <= 0:
        raise ValueError("worker and chunk sizes must be positive")
    sys.setrecursionlimit(10000)
    pending, total = state
    # The discovery walk lists negative children first. Pop from the end with
    # that same order to give certificate serialization a long completed prefix.
    pending.reverse()
    print(
        f"{label}, {total} recorded nodes, {len(pending)} unfinished branches",
        flush=True,
    )
    if not pending:
        return
    work = {}
    with ProcessPoolExecutor(
        max_workers=workers,
        mp_context=get_context("spawn"),
        initializer=initializer,
        initargs=initargs,
    ) as pool:
        while pending or work:
            while pending and len(work) < workers:
                pos, neg = pending.pop()
                # When only one branch is open, split after a single decision
                # so independent children can immediately occupy idle cores.
                budget = 1 if not pending and len(work) + 1 < workers else allowance
                future = pool.submit(explore_chunk, (pos, neg, budget))
                work[future] = (pos, neg)
            ready, _ = wait(work, return_when=FIRST_COMPLETED)
            for future in ready:
                del work[future]
                remaining, done, elapsed = future.result()
                total += done
                pending.extend(remaining)
                if done >= allowance or (not pending and not work):
                    print(
                        f"{label}, {total} recorded nodes, {len(pending) + len(work)} open branches, last {done} in {elapsed:.1f}s",
                        flush=True,
                    )


def parallel(n, k, workers, allowance):
    sys.setrecursionlimit(10000)
    return run_workers(
        workers, allowance, f"n={n} k={k}", open_branches(n, k), initialize, (n, k)
    )


def parallel_groups(design, workers, warm_pivots, allowance=96):
    sys.setrecursionlimit(10000)
    state = pending_from(design.work_prefix.with_suffix(".sqlite"))
    return run_workers(
        workers,
        allowance,
        f"n={design.n} grouped",
        state,
        initialize_groups,
        (design, warm_pivots),
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int)
    parser.add_argument("k", type=int)
    parser.add_argument("--workers", type=int, required=True)
    parser.add_argument("--chunk", type=int, default=96)
    parser.add_argument("--write-lean", action="store_true")
    args = parser.parse_args()
    if not 8 <= args.n <= 39 or args.k != 8:
        parser.error("the grouped certificate writer supports k=8 and 8 ≤ n ≤ 39")
    parallel(args.n, args.k, args.workers, args.chunk)
    if args.write_lean and not write_closed_regions(args.n, args.k):
        raise RuntimeError("the root certificate still has an open sign branch")
