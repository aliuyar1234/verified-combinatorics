"""Absorb mixed scalar products into rooted positive semidefinite Gram matrices.

For a fixed root type, W(A)W(B) corresponds to the symmetric outer
product of the two one-vertex flag functions. Allow fractions of each
scalar multiplier to enter a Gram matrix. For a triple one witness stays
outside the square, and its choice determines the weighted Gram block.
A small local SDP selects the fractions. The final success criterion is
strict integer negativity on every host.
"""

import argparse
from collections import defaultdict
from itertools import permutations
import json
from pathlib import Path

import cvxpy as cp
import numpy as np

from ch6_mul_sdp import load_products
from ch6_mul_round import table_scores
from ch6_sdp import CACHE, load_tables
from ch_check import digits, encode


def rooted_flags():
    _, ordinary, _ = load_tables(CACHE / "tables", False)
    labels = {
        (4, t, ()): sorted({f for a, b, _, _ in rows for f in (a, b)})
        for (r, t), rows in ordinary.items()
        if r == 4
    }
    for (_, r, t, k, s, *masks), rows in load_products():
        if r == 3 and k == s == 1:
            labels[r, t, tuple(masks)] = np.union1d(rows[:, 2], rows[:, 3]).tolist()
    return labels


def split_options(r, t, parents):
    if len(parents) == 2:
        return [((), *parents)]
    root = digits(t, r)
    symmetries = [perm for perm in permutations(range(r)) if encode(root, perm) == t]

    def move(mask, perm):
        return sum(1 << perm[i] for i in range(r) if mask >> i & 1)

    options = set()
    for j, keep in enumerate(parents):
        image, perm = min((move(keep, perm), perm) for perm in symmetries)
        first, second = sorted(move(m, perm) for i, m in enumerate(parents) if i != j)
        options.add(((image,), first, second))
    return sorted(options)


def witness_vector(labels, roots, mask, density):
    result = []
    for code in labels:
        graph = digits(code, roots + 1)
        edges = [graph[i][roots] for i in range(roots) if mask >> i & 1]
        result.append(
            0.0 if all(x == 1 for x in edges) else float(2 not in edges) - density
        )
    return np.array(result)


def flag_factors(rows, labels):
    index = {a: i for i, a in enumerate(labels)}
    matrix = np.zeros((len(rows), len(labels)))
    for i, (weight, row) in enumerate(rows):
        for a, v in row:
            matrix[i, index[a]] = np.sqrt(weight) * v
    return matrix


def small_cone(factors, vectors, entries):
    """Schur complement onto the span of the affected witness functions."""
    basis, values, _ = np.linalg.svd(vectors, full_matrices=True)
    rank = sum(values > values[0] * 1e-11)
    untouched = factors @ basis[:, rank:]
    basis = basis[:, :rank]
    projected = factors @ basis
    left, singular, _ = np.linalg.svd(untouched, full_matrices=False)
    if len(singular):
        left = left[:, singular > max(1e-8, singular[0] * 1e-13)]
        projected -= left @ (left.T @ projected)
    base = projected.T @ projected
    witness = basis.T @ vectors
    norm = base.copy()
    for i, j, weight in entries:
        u, v = witness[:, i], witness[:, j]
        norm += 0.5 * weight * (np.outer(u, u) + np.outer(v, v))
    eigenvalues, rotation = np.linalg.eigh(norm)
    whiten = (rotation / np.sqrt(np.maximum(eigenvalues, eigenvalues[-1] * 1e-13))).T
    base = whiten @ base @ whiten.T
    witness = whiten @ witness
    updates = []
    for i, j, weight in entries:
        u, v = witness[:, i], witness[:, j]
        updates.append(0.5 * weight * (np.outer(u, v) + np.outer(v, u)))
    return base, np.array(updates)


def absorbed_squares(matrix, labels, scale):
    values, vectors = np.linalg.eigh(matrix)
    rows = []
    for value, vector in zip(values, vectors.T, strict=True):
        if value <= 0:
            continue
        coeff = np.rint(vector * np.sqrt(value) * scale)
        row = [[a, int(v)] for a, v in zip(labels, coeff, strict=True) if v]
        if row:
            rows.append([1, row])
    return rows


def absorb(cert, scale):
    labels = rooted_flags()
    square_rows = {}
    scalars = defaultdict(list)
    original = cert["squares"] + cert["products"]
    for b in original:
        r, t, masks = b["roots"], b["type"], tuple(b.get("parents", []))
        if (r == 4 and not masks) or (r == 3 and len(masks) == 1):
            square_rows[r, t, masks] = b["factors"]
        elif (r == 4 and len(masks) == 2) or (r == 3 and len(masks) == 3):
            if len(b["factors"]) != 1 or b["factors"][0][1] != [[0, 1]]:
                raise ValueError("expected a nonnegative scalar multiplier")
            scalars[r, t].append(b)

    updated = {}
    residual = {}
    density = cert["p"] / cert["q"]
    for (r, t), blocks in scalars.items():
        options = []
        for row, b in enumerate(blocks):
            for keep, first, second in split_options(r, t, b["parents"]):
                options.append((row, keep, first, second))
        owners = np.array([o[0] for o in options])
        share = cp.Variable(len(options))
        incidence = (np.arange(len(blocks))[:, None] == owners[None, :]).astype(float)
        total = incidence @ share
        constraints = [share >= 0, total <= 1]
        matrices = {}
        for keep in sorted({o[1] for o in options}):
            key = r, t, keep
            flags = labels[key]
            factors = flag_factors(square_rows.get(key, []), flags)
            ids = [i for i, o in enumerate(options) if o[1] == keep]
            masks = sorted({m for idx in ids for m in options[idx][2:]})
            vectors = np.column_stack(
                [witness_vector(flags, r, m, density) for m in masks]
            )
            entries = [
                (
                    masks.index(options[i][2]),
                    masks.index(options[i][3]),
                    blocks[owners[i]]["factors"][0][0],
                )
                for i in ids
            ]
            base, directions = small_cone(factors, vectors, entries)
            matrices[key] = (factors.T @ factors, vectors, ids, entries)
            expression = (
                cp.vec(base, order="C")
                + directions.reshape(len(ids), -1).T @ share[ids]
            )
            constraints.append(cp.reshape(expression, base.shape, order="C") >> 0)
        priority = cp.Parameter(len(blocks), nonneg=True)
        problem = cp.Problem(cp.Maximize(priority @ total), constraints)
        priority.value = np.ones(len(blocks))
        portions = np.zeros(len(options))
        for _ in range(3):
            try:
                problem.solve(
                    solver="CLARABEL",
                    tol_feas=1e-10,
                    tol_gap_abs=1e-9,
                    tol_gap_rel=1e-10,
                    max_iter=180,
                )
            except cp.error.SolverError:
                break
            if share.value is None:
                break
            portions = np.clip(share.value, 0, 1)
            priority.value = 0.05 / (1.05 - np.minimum(incidence @ portions, 1))
        totals = incidence @ portions
        for row, b in enumerate(blocks):
            if totals[row] > 1 - 1e-6:
                portions[owners == row] /= totals[row]
                residual[id(b)] = 0
            else:
                portions[owners == row] *= 1 - 1e-9
                residual[id(b)] = round(
                    (1 - sum(portions[owners == row])) * b["factors"][0][0] * scale**2
                )
        for key, (matrix, vectors, ids, entries) in matrices.items():
            for idx, (i, j, weight) in zip(ids, entries, strict=True):
                u, v = vectors[:, i], vectors[:, j]
                matrix += (
                    0.5 * weight * portions[idx] * (np.outer(u, v) + np.outer(v, u))
                )
            updated[key] = absorbed_squares(matrix, labels[key], scale)
        print(
            "Roots, type, scalar rows fully absorbed",
            r,
            t,
            sum(residual[id(b)] == 0 for b in blocks),
            "of",
            len(blocks),
            flush=True,
        )

    out = dict(
        p=cert["p"],
        q=cert["q"],
        linear=[[k, t, m, d * scale**2] for k, t, m, d in cert["linear"]],
        squares=[],
        products=[],
    )
    for b in original:
        parents = tuple(b.get("parents", []))
        key = b["roots"], b["type"], parents
        if key in updated:
            rows = updated.pop(key)
        elif id(b) in residual:
            left = residual[id(b)]
            rows = [[left, [[0, 1]]]] if left else []
        elif b.get("extension", 1) == 0:
            rows = [[d * scale**2, row] for d, row in b["factors"]]
        else:
            rows = [[d, [[a, v * scale] for a, v in row]] for d, row in b["factors"]]
        if rows:
            out["products" if parents else "squares"].append(dict(b, factors=rows))
    for (r, t, parents), rows in updated.items():
        if rows:
            block = dict(roots=r, type=t, factors=rows)
            if parents:
                block.update(extension=1, parents=list(parents))
            out["products" if parents else "squares"].append(block)
    maximum = max((v, h) for h, v in table_scores(out).items())
    print("Exact maximum and host", maximum, flush=True)
    if maximum[0] >= 0:
        raise ValueError("refactorization exhausted the margin")
    return out


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--scale", type=int, default=10000)
    args = parser.parse_args()
    if args.scale <= 0:
        parser.error("scale must be positive")
    result = absorb(json.loads(args.certificate.read_text()), args.scale)
    args.output.write_text(json.dumps(result, separators=(",", ":")) + "\n")
