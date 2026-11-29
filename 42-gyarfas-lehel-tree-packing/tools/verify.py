"""Run the frozen-file, proof-source, axiom and kernel checks."""

import os
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean"
env = dict(os.environ)
env["PATH"] = str(Path.home() / ".elan/bin") + os.pathsep + env.get("PATH", "")


def run(args, cwd, **kwargs):
    return subprocess.run(args, cwd=cwd, env=env, check=True, **kwargs)


run(
    [
        "git",
        "diff",
        "--exit-code",
        "9f20d02",
        "--",
        "lean/TreePacking/Defs.lean",
        "lean/TreePacking/Targets.lean",
    ],
    ROOT,
)
forbidden = re.compile(
    r"\b(?:sorry|admit|axiom|native_decide|unsafe|implemented_by|extern|partial|csimp)\b|decide\s+\+native\b|\bLean\.(?:ofReduceBool|trustCompiler)\b|\bset_option[^\n]*debug"
)
expected = set()
source_files = sorted((LEAN / "TreePacking").rglob("*.lean")) + sorted(
    LEAN.glob("*.lean")
)
for path in source_files:
    source = path.read_text()
    if match := forbidden.search(source):
        raise SystemExit(f"{path}: forbidden proof token {match.group()}")
    if path.parent == LEAN:
        continue
    namespace = re.search(r"^namespace (\S+)\s*$", source, re.M).group(1)
    expected.update(
        namespace + "." + name for name in re.findall(r"^theorem (\w+)", source, re.M)
    )
verify = (LEAN / "Verify.lean").read_text()
listed = set(re.findall(r"^#print axioms (\S+)$", verify, re.M))
if expected - listed:
    raise SystemExit(
        f"missing public theorems from Verify.lean: {sorted(expected - listed)}"
    )

run(["lake", "build"], LEAN)
out = run(
    ["lake", "env", "lean", "Verify.lean"], LEAN, capture_output=True, text=True
).stdout
print(out, end="")
observed = set()
for m in re.finditer(
    r"'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",
    out,
):
    observed.add(m.group(1))
    used = set(re.findall(r"[\w.]+", m.group(2) or ""))
    unexpected = used - {"propext", "Classical.choice", "Quot.sound"}
    if unexpected:
        raise SystemExit(f"{m.group(1)}: {unexpected}")
if observed != listed:
    raise SystemExit(
        f"unexpected audit output or missing checks: {sorted(listed ^ observed)}"
    )
run(["lake", "env", "leanchecker", "TreePacking.Solution"], LEAN)
print(f"Verified {len(observed)} axiom reports and replayed TreePacking.Solution.")
