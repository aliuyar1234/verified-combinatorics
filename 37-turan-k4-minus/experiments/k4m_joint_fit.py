"""Fit nonnegative weights on fresh Gram directions and admissible rooted rows.

The input snapshots use the level-four CSDP layout with the degree ceiling.
By default the fit uses ordinary PSD matrices, signed degree differences, degree floors
and local curvature. With --auxiliary it includes all 18 blocks. The exporter rounds
the factors to exact integer squares.
"""

import argparse
import json
from pathlib import Path

import numpy as np
from scipy import sparse
from scipy.linalg import qr
from scipy.optimize import linprog


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("hosts", "tables", "published_scores", "out"):
        parser.add_argument(name, type=Path)
    parser.add_argument("snapshots", nargs="+", type=Path)
    parser.add_argument("--trial", type=float, default=0.2868875)
    parser.add_argument("--directions", type=int, default=4)
    parser.add_argument(
        "--all-local",
        action="store_true",
        help="price every curvature column against the host distribution after each LP",
    )
    parser.add_argument(
        "--radius",
        type=float,
        default=0.05,
        help="maximum positive change per normalized column; keeps the LP bounded even when threshold-dependent constraints separate all distributions",
    )
    parser.add_argument(
        "--price-grams",
        type=int,
        default=0,
        metavar="N",
        help="add up to N new negative-moment eigendirections per block in each pricing round",
    )
    parser.add_argument("--rounds", type=int, default=60)
    parser.add_argument(
        "--fresh-blocks",
        type=lambda x: set(map(int, x.split(","))),
        default=set(range(14)),
        help="comma-separated full-matrix block positions to refit",
    )
    parser.add_argument(
        "--seed-fit",
        type=Path,
        help="keep the active rooted columns and the combined newly priced Gram directions of an earlier fit",
    )
    parser.add_argument(
        "--auxiliary",
        action="store_true",
        help="also fit degree ceilings, proper-subset rows, anchored Hessian blocks and the two-root subset square",
    )
    parser.add_argument(
        "--ceilings",
        action="store_true",
        help="include the certified degree ceiling with ordinary matrices and local curvature",
    )
    args = parser.parse_args()

    def load(tag):
        return (
            sparse.load_npz(args.tables / (tag + ".npz")).astype(float).tocsc() / 5040
        )

    density = np.array(
        [
            int(m).bit_count() / 35
            for n, m in map(str.split, args.hosts.read_text().splitlines())
            if n == "7"
        ]
    )
    pub = np.load(args.published_scores) / (5040 * 1e14)
    E = load("degrees")
    _, R, pivots = qr((E.T @ E).toarray(), pivoting=True)
    E = E[:, pivots[abs(np.diag(R)) > 1e-12]]
    floors = load("degreefloor") - args.trial * load("degreeweight")
    locals_ = [load(tag) for tag in ("local11-2", "local12-3", "local11-1-1")]
    local_offset = (
        pub.shape[1]
        + 2 * E.shape[1]
        + 2 * floors.shape[1]
        + sum(load(f"subsetsize{i}").shape[1] for i in (1, 2, 3))
    )
    linear_blocks = [sparse.csc_matrix(pub), E, -E, floors]
    if args.ceilings or args.auxiliary:
        linear_blocks.append(0.28688849 * load("degreeweight") - load("degreefloor"))
    if args.auxiliary:
        linear_blocks.extend(
            args.trial * load(f"subsetsize{i}") - load(f"subsetedges{i}")
            for i in (1, 2, 3)
        )
    ordinary = sparse.hstack(linear_blocks, format="csc")
    local = sparse.hstack(locals_, format="csc")
    used = set(range(14))
    for source in args.snapshots:
        with np.load(source) as data:
            used.update(map(int, data["idx"]))
    seed_terms = json.loads(args.seed_fit.read_text()) if args.seed_fit else []
    used.update(s[1] for s, w in seed_terms if s[0] == "linear")
    seed_data = {}
    seed_source = args.out.with_name(args.out.stem + "-seed.npz").resolve()
    linear_ids = [i for i in sorted(used) if i < ordinary.shape[1]]
    local_ids = [i - local_offset for i in sorted(used) if i >= local_offset]
    columns = [*ordinary[:, linear_ids].toarray().T, *local[:, local_ids].toarray().T]
    tags = [("linear", i) for i in linear_ids + [local_offset + j for j in local_ids]]
    block = 0
    grams = []
    families = ["gram1", "gram3", "gram5"]
    if args.auxiliary:
        families.extend(["curvature4", "subsetGram"])
    for family in families:
        if family == "subsetGram":
            table = args.trial * load("subsetGramSize") - load("subsetGramEdges")
            sizes = [2]
        else:
            table = load(family)
            sizes = np.loadtxt(args.tables / (family + ".dims"), dtype=int, ndmin=1)
        offset = 0
        for k in sizes:
            matrix = table[:, offset : offset + k * k].tocsr()
            offset += k * k
            matrix = matrix / abs(matrix).max()
            if block < 14 and block not in args.fresh_blocks:
                block += 1
                continue
            if args.price_grams:
                grams.append((block, k, matrix))
            bundle = []
            for tag, w in seed_terms:
                if (
                    tag[0] != "linear"
                    and tag[1] == block
                    and isinstance(tag[2], str)
                    and tag[2].startswith("factor")
                    and w > 0
                ):
                    with np.load(tag[0]) as source_data:
                        bundle.append(np.sqrt(w) * source_data[tag[2]])
            if bundle:
                F = np.column_stack(bundle)
                key = f"factor{block}_seed"
                seed_data[key] = F
                columns.append(matrix @ (F @ F.T).ravel())
                tags.append((str(seed_source), block, key))
            for source in args.snapshots:
                with np.load(source) as data:
                    if f"X{block}" not in data:
                        continue
                    eigen, vectors = np.linalg.eigh(data[f"X{block}"])
                for rank in range(1, min(args.directions, k) + 1):
                    v = vectors[:, -rank]
                    columns.append(matrix @ np.outer(v, v).ravel())
                    tags.append((str(source.resolve()), block, -rank))
                columns.append(
                    matrix @ ((vectors * np.maximum(eigen, 0)) @ vectors.T).ravel()
                )
                tags.append((str(source.resolve()), block, "all"))
            block += 1
    if seed_data:
        np.savez(seed_source, **seed_data)
    A = np.column_stack(columns)
    del columns
    norm = np.maximum(abs(A).max(axis=0), 1e-12)
    A /= norm
    if seed_terms:
        seed_weights = {tuple(tag): w for tag, w in seed_terms}
        initial = norm * np.array(
            [
                1.0 if tag[0] == str(seed_source) else seed_weights.get(tag, 0.0)
                for tag in tags
            ]
        )
    else:
        initial = np.zeros(len(tags))
        initial[:14] = norm[:14]
    base = density + A @ initial
    pool = np.argsort(base)[-1200:]
    local_norm = np.maximum(abs(local).max(axis=0).toarray().ravel(), 1e-12)
    available = np.ones(local.shape[1], dtype=bool)
    available[local_ids] = False
    center = 0.2868885
    best = float("inf")
    for it in range(args.rounds):
        res = linprog(
            np.r_[np.zeros(len(tags)), 1.0],
            A_ub=np.column_stack([A[pool], -np.ones(len(pool))]),
            b_ub=(center - base[pool]) * 1e6,
            bounds=[(-w * 1e6, args.radius * 1e6) for w in initial] + [(None, None)],
            method="highs-ipm",
            options={
                "primal_feasibility_tolerance": 1e-9,
                "dual_feasibility_tolerance": 1e-9,
            },
        )
        if res.status == 3 and len(pool) < len(base):
            pool = np.union1d(pool, np.argsort(base)[-min(len(base), 2 * len(pool)) :])
            continue
        if not res.success:
            raise RuntimeError(res.message)
        shift = res.x[:-1] / 1e6
        scores = base + A @ shift
        bound = center + res.fun / 1e6
        print(it, len(pool), bound, max(scores), flush=True)
        if max(scores) <= bound + 5e-10:
            weights = (initial + shift) / norm
            if max(scores) < best:
                best = max(scores)
                args.out.write_text(
                    json.dumps(
                        [
                            (tag, float(w))
                            for tag, w in zip(tags, weights, strict=True)
                            if abs(w) > 1e-12
                        ],
                        indent=2,
                    )
                    + "\n"
                )
            distribution = np.zeros(len(scores))
            distribution[pool] = -res.ineqlin.marginals
            new = []
            if args.all_local:
                prices = np.asarray(local.T @ distribution).ravel() / local_norm
                more = np.flatnonzero(available & (prices < -1e-9))
                take = more[np.argsort(prices[more])[:60]]
                new.extend(local[:, take].toarray().T)
                tags.extend(("linear", int(local_offset + i)) for i in take)
                available[take] = False
            if args.price_grams:
                additions = {}
                source = args.out.with_name(
                    f"{args.out.stem}-directions-{it}.npz"
                ).resolve()
                for j, k, matrix in grams:
                    moment = (matrix.T @ distribution).reshape(k, k)
                    eigen, V = np.linalg.eigh((moment + moment.T) * 0.5)
                    negative = np.flatnonzero(eigen < -1e-9)[: args.price_grams]
                    for rank in negative:
                        key = f"factor{j}_{rank}"
                        F = V[:, rank : rank + 1]
                        additions[key] = F
                        new.append(matrix @ (F @ F.T).ravel())
                        tags.append((str(source), j, key))
                    if len(negative) > 1:
                        key = f"factor{j}_combined"
                        F = V[:, negative] * np.sqrt(-eigen[negative])
                        additions[key] = F
                        new.append(matrix @ (F @ F.T).ravel())
                        tags.append((str(source), j, key))
                if additions:
                    np.savez(source, **additions)
            if not new:
                return
            added = np.column_stack(new)
            scale = np.maximum(abs(added).max(axis=0), 1e-12)
            A = np.column_stack([A, added / scale])
            norm = np.r_[norm, scale]
            initial = np.r_[initial, np.zeros(len(scale))]
            continue
        others = np.setdiff1d(np.flatnonzero(scores > bound + 2e-12), pool)
        pool = np.r_[pool, others[np.argsort(scores[others])[-250:]]]
    if not np.isfinite(best):
        raise RuntimeError("iteration limit before finding an all-host fit")
    print("iteration limit; best all-host fit", best, flush=True)


if __name__ == "__main__":
    main()
