"""Price additional tree shapes against the current dual configuration."""

import argparse
import json
from pathlib import Path
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix

from check_cover import check_data
from price import Pricer


def refine(root, bank, dest):
    rows = np.load(bank).astype(float)
    hi = np.full(64, None)
    hi[root] = 0
    known = {tuple(w) for w in rows}
    pricer = Pricer(root, 2048, detours=True)
    for rep in range(160):
        p = linprog(
            rows.sum(1),
            A_ub=csc_matrix(-rows[:, np.arange(64) != root].T),
            b_ub=-np.ones(63),
        )
        x = np.zeros(64)
        x[np.arange(64) != root] = -p.ineqlin.marginals
        fresh = []
        for w in pricer.price(x):
            key = tuple(w)
            if key not in known:
                fresh.append(w)
                known.add(key)
        if not fresh or p.fun < 64 - 1e-6:
            break
        rows = np.vstack([rows, fresh])
    active = [
        (int(np.ceil(v * 10**10)), w.astype(int).tolist())
        for v, w in zip(p.x, rows)
        if v > 0
    ]
    data = {"factors": [1, 1], "root": root, "terms": active}
    print("certificate", *check_data(data), flush=True)
    Path(dest).write_text(json.dumps(data, separators=(",", ":")) + "\n")


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("root", type=int)
    p.add_argument("bank")
    p.add_argument("dest")
    a = p.parse_args()
    refine(a.root, a.bank, a.dest)
