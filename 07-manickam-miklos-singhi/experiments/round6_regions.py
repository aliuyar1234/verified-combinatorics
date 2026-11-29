"""Serialize closed sign-tree branches as independently checkable Lean modules."""

import argparse
from functools import lru_cache
import hashlib
import json
from math import comb
from pathlib import Path
import sqlite3
import subprocess
import struct
import tempfile


HERE = Path(__file__).resolve().parent
LEAN = HERE.parent / "lean" / "MMSConjecture"


def replace_text(path, content):
    if path.exists() and path.read_text() == content:
        return
    path.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(mode="w", dir=path.parent, delete=False) as tmp:
        tmp.write(content)
    staged = Path(tmp.name)
    staged.chmod(0o644)
    staged.replace(path)


class RegionWriter:
    def __init__(self, n, k):
        self.n, self.k = n, k
        self.size = comb(n, k)
        self.goal = comb(n - 1, k - 1)
        self.prefix = f"MMSConjecture.Certificates.N{n}K{k}"
        self.folder = LEAN / "Certificates" / f"N{n}K{k}"
        self.parts = 0

    @lru_cache(maxsize=None)
    def box(self, index):
        remainder = self.size - 1 - index
        low = 0
        values = []
        for coord in range(self.k):
            high = self.n - self.k + coord
            while low < high:
                mid = (low + high) // 2
                if comb(self.n - mid - 1, self.k - coord) > remainder:
                    low = mid + 1
                else:
                    high = mid
            values.append(low)
            remainder -= comb(self.n - low - 1, self.k - coord)
            low += 1
        return "[" + ",".join(map(str, values)) + "]"

    def write(self, tree, pos, neg, *, root=False):
        n, k = self.n, self.k
        self.parts += 1
        part = self.parts
        imports = set()
        boxes = {}
        declarations = []
        pairs = (self.size + 1) // 2

        def named(index):
            if index not in boxes:
                boxes[index] = f"box{len(boxes)}"
                declarations.append(
                    f"private noncomputable def {boxes[index]} : List (Fin {n}) := {self.box(index)}"
                )
            return boxes[index]

        def boxlist(indices, formatter):
            return "[" + ",".join(map(formatter, reversed(indices))) + "]"

        declarations.append(
            f"private noncomputable def seedPos : List (List (Fin {n})) := {boxlist(pos, named)}"
        )
        declarations.append(
            f"private noncomputable def seedNeg : List (List (Fin {n})) := {boxlist(neg, named)}"
        )
        declarations.append("private noncomputable def zeroMask : Nat := 0")
        terms = " ".join(map(self.box, pos))
        declarations.append(
            f"private noncomputable def seedMask : Nat := unionDigits% {n} 1 1 zeroMask {terms}".rstrip()
        )
        declarations.append(
            "private theorem seedEq : fullUnion 1 seedPos = seedMask := by decide +kernel"
        )
        declarations.append(
            f"private theorem thresholdOK : binom {n - 1} {k - 1} ≤ {self.goal} := by decide +kernel"
        )
        declarations.append(
            f"private noncomputable def tally := Packed.blockPopulation 1 {pairs} 5"
        )
        number = 0

        def node(t, p, q, m, eq, last, tail):
            nonlocal number
            i = number
            number += 1
            ty = f"SignCertificate.Excludes {n - 1} {k - 1} {p} {q}"
            if t[0] == "part":
                imports.add(t[1])
                return f"region{t[1]}"
            if t[0] == "split":
                pivot = t[1]
                x = named(pivot)
                steps = tail + (pivot,)
                nextmask, nexteq = f"mask{i}", f"eq{i}"
                declarations.extend(
                    [
                        f"private noncomputable def pos{i} := {x} :: {p}",
                        f"private noncomputable def neg{i} := {x} :: {q}",
                    ]
                )
                base = f"congrArg (fun a => fullMask 1 {x} ||| a) {eq}"
                if len(steps) >= 8:
                    terms = " ".join(map(self.box, steps))
                    declarations.append(
                        f"private noncomputable def {nextmask} : Nat := unionDigits% {n} 1 1 {last} {terms}"
                    )
                    declarations.append(
                        f"private theorem cached{i} : fullMask 1 {x} ||| {m} = {nextmask} := by decide +kernel"
                    )
                    proof = f"({base}).trans cached{i}"
                    nextlast, nexttail = nextmask, ()
                else:
                    declarations.append(
                        f"private noncomputable def {nextmask} := fullMask 1 {x} ||| {m}"
                    )
                    proof, nextlast, nexttail = base, last, steps
                declarations.append(
                    f"private theorem {nexteq} : fullUnion 1 pos{i} = {nextmask} := {proof}"
                )
                right = node(t[3], p, f"neg{i}", m, eq, last, tail)
                left = node(t[2], f"pos{i}", q, nextmask, nexteq, nextlast, nexttail)
                proof = f"SignCertificate.splitExcludes {x} (by decide) {left} {right}"
            else:
                _, ns, ps = t

                def rows(values):
                    return (
                        "[" + ",".join(f"({n * v},{named(j)})" for j, v in values) + "]"
                    )

                baseline = k * (sum(v for _, v in ns) - sum(v for _, v in ps))
                declarations.append(
                    f"private noncomputable def leaf{i} : SignCertificate.Tree {n} := .leaf {rows(ns)} {rows(ps)} {baseline}"
                )
                declarations.append(
                    f"private theorem checked{i} : leaf{i}.checkCount tally {k - 1} {self.goal} {m} {p} {q} := by decide +kernel"
                )
                proof = f"SignCertificate.excludesBlocks (pairs:={pairs}) (steps:=5) leaf{i} thresholdOK {eq} checked{i}"
            declarations.append(f"private theorem ok{i} : {ty} := {proof}")
            return f"ok{i}"

        result = node(tree, "seedPos", "seedNeg", "seedMask", "seedEq", "seedMask", ())
        public_type = f"SignCertificate.Excludes {n - 1} {k - 1} {boxlist(pos, self.box)} {boxlist(neg, self.box)}"
        body = [
            "import MMSConjecture.BlockCertificate",
            "import MMSConjecture.CertificateLiterals",
        ]
        body += [f"import {self.prefix}.Part{j:05}" for j in sorted(imports)]
        body.extend(
            [
                "",
                f"namespace MMSConjecture.N{n}K{k}",
                "",
                "set_option Elab.async false",
                "set_option maxRecDepth 65536",
                "set_option maxHeartbeats 0",
                "",
                *declarations,
                "",
                f"theorem region{part} : {public_type} := {result}",
                "",
                f"end MMSConjecture.N{n}K{k}",
                "",
            ]
        )
        replace_text(self.folder / f"Part{part:05}.lean", "\n".join(body))
        if root:
            body = [
                f"import {self.prefix}.Part{part:05}",
                "",
                "namespace MMSConjecture",
                "",
                f"theorem size_{n}_{k} : MMSHolds {n} {k} := SignCertificate.provesExcludes N{n}K{k}.region{part}",
                "",
                "end MMSConjecture",
                "",
            ]
            replace_text(LEAN / f"Size{n}K{k}.lean", "\n".join(body))
        return ("part", part), 0


def write_closed_regions(n, k, *, limit=128):
    writer = RegionWriter(n, k)
    db = HERE / "target" / f"search-{n}-{k}.sqlite"
    with sqlite3.connect(f"file:{db}?mode=ro", uri=True) as conn:
        data = dict(conn.execute("select key,result from nodes"))
    visited = 0

    def visit(pos, neg):
        nonlocal visited
        path = pos + (-1,) + neg
        key = hashlib.blake2b(
            struct.pack(f"={len(path)}i", *path), digest_size=20
        ).digest()
        entry = data.get(key)
        if entry is None:
            return None, 0
        visited += 1
        item = json.loads(entry)
        if item[0] == "leaf":
            tree, count = item, 1
        else:
            pivot = item[1]
            right, rc = visit(pos, neg + (pivot,))
            # Publish only the completed DFS prefix. Workers may finish later
            # branches first, but published module names must remain stable.
            if right is None:
                return None, 0
            left, lc = visit(pos + (pivot,), neg)
            if left is None:
                return None, 0
            tree, count = ("split", pivot, left, right), 1 + lc + rc
        root = not pos and not neg
        if count >= limit or root:
            return writer.write(tree, pos, neg, root=root)
        return tree, count

    root, _ = visit((), ())
    print(
        f"n={n}, k={k}, {visited} search nodes, {writer.parts} closed modules, complete={root is not None}"
    )
    return root is not None


def check_modules(folder, prefix, final_module, jobs):
    """Run ordinary Lake targets with at most jobs new proof modules per batch."""
    if jobs < 1:
        raise ValueError("jobs must be positive")
    dependencies = {}
    for path in sorted(folder.glob("Part*.lean")):
        name = f"{prefix}.{path.stem}"
        needed = set()
        with path.open() as source:
            for line in source:
                if not line.startswith("import "):
                    break
                module = line.split()[1]
                if module.startswith(prefix + "."):
                    needed.add(module)
        dependencies[name] = needed
    if not dependencies:
        raise ValueError(f"no certificate modules in {folder}")
    checked = set()
    while len(checked) < len(dependencies):
        ready = [
            name
            for name, needs in dependencies.items()
            if name not in checked and needs <= checked
        ][:jobs]
        if not ready:
            raise ValueError("the certificates have a missing or circular import")
        subprocess.run(["lake", "build", *ready], cwd=LEAN.parent, check=True)
        checked.update(ready)
        print(
            f"checked {len(checked)} of {len(dependencies)} modules for {folder.name}",
            flush=True,
        )
    if final_module and (LEAN / f"{final_module}.lean").is_file():
        subprocess.run(
            ["lake", "build", f"MMSConjecture.{final_module}"],
            cwd=LEAN.parent,
            check=True,
        )


def check_regions(n, k, jobs):
    writer = RegionWriter(n, k)
    check_modules(writer.folder, writer.prefix, f"Size{n}K{k}", jobs)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int)
    parser.add_argument("k", type=int)
    parser.add_argument(
        "--check-jobs",
        type=int,
        metavar="N",
        help="check the Lean modules already on disk in batches of N",
    )
    args = parser.parse_args()
    if args.check_jobs is None:
        write_closed_regions(args.n, args.k)
    else:
        check_regions(args.n, args.k, args.check_jobs)
