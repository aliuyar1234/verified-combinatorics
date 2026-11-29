"""Replay exactly the project's built source modules with the standalone Lean checker."""

import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory


def replay(jobs):
    objects = Path(".lake/build/lib/lean").resolve()
    sources = [
        Path("CaccettaHaggkvist.lean"),
        *Path("CaccettaHaggkvist").rglob("*.lean"),
    ]
    # Old incremental builds can contain modules whose sources were removed.
    # Hard links present the exact built objects under a clean namespace.
    with TemporaryDirectory(prefix="replay-", dir=".lake") as temporary:
        clean = Path(temporary).resolve()
        for source in sources:
            module = source.with_suffix(".olean")
            target = clean / module
            target.parent.mkdir(parents=True, exist_ok=True)
            os.link(objects / module, target)
            for suffix in (".server", ".private"):
                part = objects / (str(module) + suffix)
                if part.exists():
                    os.link(part, clean / (str(module) + suffix))
        dependencies = [
            entry
            for entry in os.environ.get("LEAN_PATH", "").split(os.pathsep)
            if entry and Path(entry).resolve() != objects
        ]
        env = dict(
            os.environ,
            LEAN_PATH=os.pathsep.join([str(clean), *dependencies]),
            LEAN_NUM_THREADS=str(jobs),
        )
        print(f"Replaying {len(sources)} project modules", flush=True)
        expected = {".".join(p.with_suffix("").parts) for p in sources}
        replayed = set()
        command = ["leanchecker", "--verbose", "CaccettaHaggkvist"]
        with subprocess.Popen(
            command, env=env, stdout=subprocess.PIPE, text=True
        ) as proc:
            for line in proc.stdout:
                print(line, end="", flush=True)
                if line.startswith("replaying "):
                    replayed.add(line.removeprefix("replaying ").strip())
            if proc.wait() != 0:
                raise subprocess.CalledProcessError(proc.returncode, command)
        if replayed != expected:
            raise RuntimeError(
                f"Unexpected replay coverage: {sorted(replayed ^ expected)}"
            )


if __name__ == "__main__":
    replay(int(sys.argv[1]))
