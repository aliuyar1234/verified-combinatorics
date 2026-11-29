"""Translate optimizer column indices to explicit colored root masks."""

from pathlib import Path
from argparse import ArgumentParser
import json

p = ArgumentParser()
for arg in ("base", "candidate", "tables", "out"):
    p.add_argument(arg, type=Path)
args = p.parse_args()
out = json.loads(args.base.read_text())
candidate = json.loads(args.candidate.read_text())
out["p"], out["q"] = candidate["target"]
out["weight_denominator"] = candidate["scale"]
weights = candidate["weights"]
out["block_weights"] = [dict(weights["frv"]).get(i, 0) for i in range(14)]
rows = []
for name, entries in weights.items():
    if not entries or name == "frv":
        continue
    label = {"degrees": "degrees", "floor": "degreefloor", "local11-2": "local11-2"}[
        name
    ]
    masks = [int(s) for s in (args.tables / (label + ".labels")).read_text().split()]
    rows.extend(dict(kind=name, colex_mask=masks[i], weight=w) for i, w in entries)
out["root_rows"] = rows
args.out.write_text(json.dumps(out, indent=2) + "\n")
