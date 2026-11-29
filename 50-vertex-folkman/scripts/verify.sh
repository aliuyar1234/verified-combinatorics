#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
git diff --exit-code 9efb28a -- lean/VertexFolkman/{Defs,Targets}.lean
python3 - <<'PY'
from pathlib import Path
import re
denied = re.compile(r'\b(sorry|admit|axiom|native_decide|implemented_by|extern|unsafe|partial)\b|Lean\.(ofReduceBool|trustCompiler)')
files = sorted(Path('lean').rglob('*.lean'))
assert files
for file in files:
    for i, line in enumerate(file.read_text().splitlines(), 1):
        if match := denied.search(line):
            raise SystemExit(f'{file}:{i} contains {match.group()}')
print(f'Forbidden-token scan passed for {len(files)} Lean files')
PY
cd lean
lake build
lake env lean Verify.lean
lake env leanchecker VertexFolkman.Solution
