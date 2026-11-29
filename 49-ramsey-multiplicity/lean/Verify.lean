import Lean
import RamseyMult.Solution

#check (RamseyMult.Solution.beat_erdos_k4 : RamseyMult.Target_Beat_Erdos_K4)
#check (RamseyMult.Solution.beat_erdos_k5 : RamseyMult.Target_Beat_Erdos_K5)
#check (RamseyMult.Solution.beat_parczyk_k4 : RamseyMult.Target_Beat_Parczyk2025_K4)
#check (RamseyMult.Solution.beat_parczyk_k5 : RamseyMult.Target_Beat_Parczyk2025_K5)
#check (RamseyMult.Solution.k5_below_00170 : RamseyMult.Target_K5_Below_00170)
#check (RamseyMult.Solution.k5_below_00168 : RamseyMult.Target_K5_Below_00168)

open Lean Elab Command in
run_cmd do
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  for (name, _) in (← getEnv).constants.toList do
    unless Name.isPrefixOf `RamseyMult name || Name.isPrefixOf `ErdosC89b name do continue
    count := count + 1
    let deps ← collectAxioms name
    for dep in deps do
      unless allowed.contains dep do
        throwError "{name} depends on {dep}"
    if name.getPrefix == `RamseyMult.Solution then
      elabCommand (← `(#print axioms $(mkIdent name)))
  logInfo m!"Audited {count} declarations under RamseyMult and ErdosC89b"
