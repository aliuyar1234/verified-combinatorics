import Lean
import GallaiPath.Solution

open Lean Elab Command in
run_cmd do
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let env ← getEnv
  let mut total := 0
  let mut theorems := 0
  for (name, info) in env.constants.toList do
    unless Name.isPrefixOf `GallaiPath.Solution name do continue
    let deps ← collectAxioms name
    for dep in deps do
      unless allowed.contains dep do
        throwError "{name} depends on {dep}"
    total := total + 1
    if info matches .thmInfo _ then
      theorems := theorems + 1
      logInfo m!"{name}: {deps}"
  unless theorems > 0 do throwError "No solution theorems found"
  logInfo m!"Audited {total} declarations under GallaiPath.Solution, including {theorems} theorem declarations"
