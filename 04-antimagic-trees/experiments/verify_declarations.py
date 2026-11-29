"""Generate or check the axiom inventory for public declarations in this library."""
import argparse
import os
from pathlib import Path
import re
import subprocess

base = Path(__file__).resolve().parents[1]
inventory = base / 'lean/AntimagicTrees/Verify.lean'
parser = argparse.ArgumentParser()
parser.add_argument('--generate', action='store_true')
parser.add_argument('--log', type=Path, default=base/'experiments/round2_axioms.log')
args = parser.parse_args()

if args.generate:
    # Read the imported Lean environment to include structures, projections,
    # instances, generated recursors and equation lemmas.
    query = """import AntimagicTrees
import Lean.Elab.Command
open Lean Elab Command in
run_cmd do
  for (name, _) in (← getEnv).constants.toList do
    if Name.isPrefixOf `AntimagicTrees name && !name.isInternal then
      IO.println name
"""
    env = os.environ.copy()
    env['PATH'] = f"{Path.home()}/.elan/bin:{env['PATH']}"
    subprocess.run(['lake', 'build', '+AntimagicTrees'], cwd=base/'lean', env=env, check=True)
    proc = subprocess.run(['lake', 'env', 'lean', '--stdin'], cwd=base/'lean', env=env,
                          input=query, text=True, capture_output=True, check=True)
    names = sorted(proc.stdout.splitlines())
    if not names or any(not name.startswith('AntimagicTrees.') for name in names):
        raise SystemExit(f'Unexpected Lean declaration output: {proc.stdout[:250]}')
    inventory.write_text('import AntimagicTrees\n\n'+''.join(f'#print axioms {n}\n' for n in names))
else:
    names = {line.removeprefix('#print axioms ') for line in inventory.read_text().splitlines()
             if line.startswith('#print axioms ')}
    allowed = {'propext', 'Classical.choice', 'Quot.sound'}
    observed = set()
    for line in args.log.read_text().splitlines():
        match = re.fullmatch(r"'([^']+)' (?:depends on axioms: \[(.*)\]|does not depend on any axioms)", line)
        if not match:
            raise SystemExit('Unexpected audit line: '+line)
        name, axioms = match.groups()
        if name in observed:
            raise SystemExit('Duplicate audit line: '+name)
        observed.add(name)
        if axioms and not set(axioms.split(', ')) <= allowed:
            raise SystemExit('Forbidden dependency: '+line)
    if observed != names:
        raise SystemExit('Missing or unexpected declarations: '+repr(observed ^ names))
    print(f'{len(names)} public declarations audited. Only the three standard axioms appeared.')
