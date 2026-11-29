"""Restricted host/constraint generation with CSDP and published Gram directions.

The maximum is always rescored on every host. Output is exploratory floating point.
"""

import argparse
from pathlib import Path
import subprocess
import numpy as np
import scipy.sparse as sp
from scipy.linalg import qr


def main():
    ap = argparse.ArgumentParser()
    for arg in ("hosts", "tables", "pub", "csdp", "work"):
        ap.add_argument(arg, type=Path)
    ap.add_argument("--level", type=int, choices=range(1, 5), default=4)
    ap.add_argument(
        "--pool",
        type=Path,
        help="restart with the host and linear-column indices in a saved pool",
    )
    ap.add_argument("--iterations", type=int, default=12)
    ap.add_argument(
        "--rolling-hosts",
        type=int,
        help="retain this many hosts using the current dual masses and newly violated constraints",
    )
    ap.add_argument(
        "--subset-gram",
        action="store_true",
        help="include the two-root subset square matrix",
    )
    ap.add_argument("--add-hosts", type=int, default=250)
    ap.add_argument("--trace-penalty", type=float, default=1e-7)
    ap.add_argument("--initial-hosts", type=int, default=320)
    ap.add_argument(
        "--degree-ceiling",
        action="store_true",
        help="also impose the independently verified Gram upper bound on normalized degrees",
    )
    ap.add_argument("--target", type=float, default=0.28688)
    ap.add_argument(
        "--without-auxiliary",
        action="store_true",
        help="retain only ordinary Gram, signed degrees, floors and local curvature in the full column layout",
    )
    ap.add_argument(
        "--initial-solution",
        type=Path,
        help="warm start the first solve from a CSDP solution for this exact pool and full column layout",
    )
    args = ap.parse_args()
    if args.without_auxiliary and (
        args.level != 4 or not args.degree_ceiling or args.subset_gram
    ):
        ap.error(
            "--without-auxiliary requires level 4 with --degree-ceiling for column numbering, and excludes --subset-gram"
        )
    args.work.mkdir(exist_ok=True, parents=True)
    d = np.array(
        [
            int(v).bit_count() / 35
            for n, v in map(str.split, args.hosts.read_text().splitlines())
            if n == "7"
        ]
    )

    def load(name):
        return sp.load_npz(args.tables / (name + ".npz")).astype(float).tocsc() / 5040

    pub = np.load(args.pub) / (5040 * 1e14)
    maximal = d + pub.sum(axis=1)
    active = set(np.argsort(maximal)[-args.initial_hosts :])
    # Every block has a single scale across all its columns.
    cones = []
    for tag in ["gram1", "gram3", "gram5"] + (
        ["curvature4"] if args.level >= 3 and not args.without_auxiliary else []
    ):
        mat = load(tag)
        offset = 0
        for k in np.loadtxt(args.tables / (tag + ".dims"), dtype=int, ndmin=1):
            m = mat[:, offset : offset + k * k]
            offset += k * k
            m = m / abs(m).max()
            cones.append((int(k), m.tocsr()))
    if args.subset_gram:
        if args.level < 4:
            ap.error("--subset-gram requires --level 4")
        m = args.target * load("subsetGramSize") - load("subsetGramEdges")
        cones.append((2, (m / abs(m).max()).tocsr()))
    lin = [sp.csc_matrix(pub)]
    if args.level >= 2:
        E = load("degrees")
        _, r, idx = qr((E.T @ E).toarray(), pivoting=True)
        E = E[:, idx[abs(np.diag(r)) > 1e-12]]
        lin.extend([E, -E, load("degreefloor") - args.target * load("degreeweight")])
        if args.degree_ceiling:
            lin.append(0.28688849 * load("degreeweight") - load("degreefloor"))
    if args.level >= 4:
        lin.extend(
            args.target * load("subsetsize" + str(i)) - load("subsetedges" + str(i))
            for i in (1, 2, 3)
        )
    initial = sum(m.shape[1] for m in lin)
    if args.level >= 3:
        lin.extend(load(k) for k in ("local11-2", "local12-3", "local11-1-1"))
    linear = sp.hstack(lin, format="csc")
    linear = linear.multiply(
        1 / np.maximum(abs(linear).max(axis=0).toarray().ravel(), 1e-10)
    ).tocsr()
    allowed = set(range(linear.shape[1]))
    if args.without_auxiliary:
        allowed = set(range(14 + 2 * E.shape[1] + load("degreefloor").shape[1])) | set(
            range(initial, linear.shape[1])
        )
    selected = set(range(initial)) & allowed
    if args.pool:
        pool = np.load(args.pool)
        active = set(map(int, pool["hosts"]))
        selected.update(set(map(int, pool["columns"])) & allowed)
    for it in range(args.iterations):
        host = sorted(active)
        idx = sorted(selected)
        np.savez(args.work / f"pool-{it}.npz", hosts=host, columns=idx)
        nh = len(host)
        b = len(cones) + 1
        nvar = len(idx) + 1
        # Variables are PSD corrections, nonnegative coefficients, reward y
        # and a slack per host. Enforce y + corrections + slack = 1-density.
        with (args.work / "problem.dat-s").open("w") as f:
            print(nh + 1, len(cones) + 1, sep="\n", file=f)
            print(*(k for k, _ in cones), -(nvar + nh + 1), file=f)
            print(*(1 - d[h] for h in host), 0.7143, file=f)
            eps = args.trace_penalty
            for bid, (k, m) in enumerate(cones, 1):
                for j in range(1, k + 1):
                    print(0, bid, j, j, -eps, file=f)
                z = m[host].tocoo()
                for u, v, a in zip(z.row, z.col, z.data):
                    i, j = divmod(int(v), k)
                    if i <= j:
                        print(u + 1, bid, i + 1, j + 1, a, file=f)
            for j in range(1, nvar):
                print(0, b, j, j, -eps, file=f)
            print(0, b, nvar, nvar, 1, file=f)
            z = linear[host][:, idx].tocoo()
            for u, v, a in zip(z.row, z.col, z.data):
                print(u + 1, b, v + 1, v + 1, a, file=f)
            for u in range(nh):
                print(u + 1, b, nvar, nvar, 1, file=f)
                print(u + 1, b, nvar + u + 1, nvar + u + 1, 1, file=f)
            # Bound the reward even when the sampled primal host set is infeasible.
            print(nh + 1, b, nvar, nvar, 1, file=f)
            print(nh + 1, b, nvar + nh + 1, nvar + nh + 1, 1, file=f)
        command = [args.csdp.resolve(), "problem.dat-s", "solution"]
        if it == 0 and args.initial_solution:
            command.append(args.initial_solution.resolve())
        with (args.work / f"solve-{it}.log").open("w") as f:
            proc = subprocess.run(
                command,
                cwd=args.work,
                stdout=f,
                stderr=subprocess.STDOUT,
            )
        if proc.returncode < 0:
            # A cold native solve can terminate inside the external linear algebra
            # library. Keep the failed log and retry once in a fresh process.
            with (args.work / f"cold-retry-{it}.log").open("w") as f:
                proc = subprocess.run(
                    [args.csdp.resolve(), "problem.dat-s", "solution"],
                    cwd=args.work,
                    stdout=f,
                    stderr=subprocess.STDOUT,
                )
        if proc.returncode == 7:
            # Continue from CSDP's best iterate when the cold solve stalls.
            restart = args.work / "restart.sol"
            (args.work / "solution").replace(restart)
            with (args.work / f"restart-{it}.log").open("w") as f:
                proc = subprocess.run(
                    [args.csdp.resolve(), "problem.dat-s", "solution", restart.name],
                    cwd=args.work,
                    stdout=f,
                    stderr=subprocess.STDOUT,
                )
        if proc.returncode not in (0, 3):
            raise RuntimeError(f"CSDP returned {proc.returncode}")
        X = [np.zeros((k, k)) for k, _ in cones]
        w = np.zeros(nvar)
        with (args.work / "solution").open() as f:
            distrib = np.fromstring(next(f), sep=" ")[:nh]
            for line in f:
                which, t, i, j, v = line.split()
                if which != "2":
                    continue
                t, i, j = int(t) - 1, int(i) - 1, int(j) - 1
                if t < len(X):
                    X[t][i, j] = X[t][j, i] = float(v)
                elif i < nvar:
                    w[i] = float(v)
        adjusted = d + linear[:, idx] @ w[:-1]
        for (_, m), x in zip(cones, X):
            ev, vec = np.linalg.eigh(x)
            adjusted += m @ ((vec * np.maximum(ev, 0)) @ vec.T).ravel()
        worst = adjusted.max()
        print(
            it,
            "hosts",
            nh,
            "linear",
            len(idx),
            "restricted",
            1 - w[-1],
            "all",
            worst,
            "above trial",
            np.count_nonzero(adjusted >= args.target),
            flush=True,
        )
        np.savez(
            args.work / f"candidate-{it}.npz",
            idx=idx,
            host_indices=host,
            distribution=distrib,
            w=w,
            **{f"X{i}": x for i, x in enumerate(X)},
        )
        missing = np.array(sorted(set(range(len(d))) - active), dtype=int)
        violated = missing[adjusted[missing] > 1 - w[-1] + 1e-8]
        more = set(violated[np.argsort(adjusted[violated])[-args.add_hosts :]])
        violation = linear[host].T @ distrib
        missing_rows = np.array(sorted(allowed - selected), dtype=int)
        violated_rows = missing_rows[violation[missing_rows] < -1e-7]
        extra = set(violated_rows[np.argsort(violation[violated_rows])[:40]])
        if not more and not extra:
            break
        if args.rolling_hosts and len(active) + len(more) > args.rolling_hosts:
            keep = max(1, args.rolling_hosts - len(more))
            priority = np.lexsort((adjusted[host], distrib))
            active = set(np.asarray(host)[priority[-keep:]].tolist())
        active.update(more)
        selected.update(extra)


if __name__ == "__main__":
    main()
