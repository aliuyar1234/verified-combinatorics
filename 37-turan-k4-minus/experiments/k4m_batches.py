"""Generate kernel-check shards and assemble their interval proofs."""

import argparse
from pathlib import Path


def tree(names):
    if len(names) == 1:
        return names[0]
    k = len(names) // 2
    return f"(join {tree(names[:k])} {tree(names[k:])})"


def write_if_changed(path, contents):
    if not path.exists() or path.read_text() != contents:
        path.write_text(contents)


def batches(base, folder, imports, tests, chunk, step):
    path = base / folder
    path.mkdir(exist_ok=True)
    modules = []
    proofs = {name: [] for name, _, _ in tests}
    nmod = max((count + chunk - 1) // chunk for _, _, count in tests)
    for mod in range(nmod):
        threaded = folder == "ShapeChecks7" and mod >= 12
        fast_gram = folder == "ShapeChecks7" and mod >= 100
        fast_host = folder == "ClassChecks7" and mod >= 84
        source = (
            "FastHost"
            if fast_host
            else "FastGram"
            if fast_gram
            else "FastFive"
            if threaded
            else imports
        )
        code = [
            f"import TuranK4Minus.{source}",
            "import TuranK4Minus.CheckSpan",
            f"namespace TuranK4Minus.{folder}.B{mod}",
            (
                "open CheckSpan"
                if folder
                in ("ActiveChecks7", "StrongChecks7", "JointShapeChecks7", "SixChecks7")
                else "open Check7 CheckSpan"
            ),
            "set_option maxHeartbeats 0",
            "set_option maxRecDepth 20000",
        ]
        for name, pred, count in tests:
            start = mod * chunk
            end = min(start + chunk, count)
            if start >= end:
                continue
            pieces = []
            test = (
                "FastHost.check"
                if fast_host
                else "FastGram.check"
                if fast_gram
                else "FastFive.check .five"
                if threaded and name == "five"
                else pred
            )
            for i in range(start, end, step):
                last = min(i + step, end)
                code.append(
                    f"private theorem {name}{i} : run ({test}) {i} {last - i} = true := by decide +kernel"
                )
                pieces.append(f"(sound {name}{i})")
            proof = tree(pieces)
            if fast_host:
                proof = f"by\n  intro i lo hi\n  apply FastHost.correct\n  exact ({proof} : Span ({test}) {start} {end}) i lo hi"
            elif test != pred:
                bridge = "FastGram.check_eq" if fast_gram else "FastFive.check_eq"
                proof = f"by\n  intro i lo hi\n  rw [← {bridge}]\n  exact ({proof} : Span ({test}) {start} {end}) i lo hi"
            code.append(f"theorem {name} : Span ({pred}) {start} {end} := {proof}")
            proofs[name].append(f"B{mod}.{name}")
        code.append(f"end TuranK4Minus.{folder}.B{mod}")
        write_if_changed(path / f"B{mod}.lean", "\n".join(code) + "\n")
        modules.append(f"import TuranK4Minus.{folder}.B{mod}")
    out = modules + [
        f"namespace TuranK4Minus.{folder}",
        (
            "open CheckSpan"
            if folder
            in ("ActiveChecks7", "StrongChecks7", "JointShapeChecks7", "SixChecks7")
            else "open Check7 CheckSpan"
        ),
    ]
    for name, pred, count in tests:
        out.append(f"theorem {name} : Span ({pred}) 0 {count} := {tree(proofs[name])}")
    out.append(f"end TuranK4Minus.{folder}")
    write_if_changed(base / (folder + ".lean"), "\n".join(out) + "\n")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("lean_dir", type=Path)
    p.add_argument(
        "kind", choices=["hosts", "shapes", "activity", "strong", "joint-shapes", "six"]
    )
    args = p.parse_args()
    if args.kind == "six":
        batches(
            args.lean_dir,
            "SixChecks7",
            "SixEval",
            [("roots", "SixEval.check", 106)],
            4,
            1,
        )
    elif args.kind == "joint-shapes":
        batches(
            args.lean_dir,
            "JointShapeChecks7",
            "JointEval",
            [
                (name, "JointEval.check ." + name, n)
                for name, n in (
                    ("one", 15),
                    ("three", 1106),
                    ("five", 22682),
                    ("degree", 150),
                )
            ],
            128,
            4,
        )
    elif args.kind == "strong":
        batches(
            args.lean_dir,
            "StrongChecks7",
            "StrongHost",
            [("hosts", "StrongHost.check", 8157)],
            64,
            4,
        )
    elif args.kind == "hosts":
        batches(
            args.lean_dir,
            "ClassChecks7",
            "ClassKernel7",
            [("hosts", "hostOK", 8157)],
            32,
            4,
        )
    elif args.kind == "shapes":
        batches(
            args.lean_dir,
            "ShapeChecks7",
            "ShapeKernel",
            [
                ("one", "fastShapeOK .one", 15),
                ("three", "fastShapeOK .three", 1106),
                ("five", "fastShapeOK .five", 22682),
                ("degree", "fastShapeOK .degree", 150),
            ],
            96,
            4,
        )
    else:
        batches(
            args.lean_dir,
            "ActiveChecks7",
            "Active5",
            [("active", "Active5.activityOK", 1024)],
            32,
            4,
        )
