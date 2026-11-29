import Lean
import VertexFolkman.Solution

#print axioms VertexFolkman.Solution.calibration
#print axioms VertexFolkman.Solution.fv334Upper14
#print axioms VertexFolkman.Solution.fv3334Upper51
#print axioms VertexFolkman.Witness61.byDistance
#print axioms VertexFolkman.Solution.fv3334Upper61
#print axioms VertexFolkman.Solution.beat66
#print axioms VertexFolkman.Solution.le60
#print axioms VertexFolkman.Solution.le55
#print axioms VertexFolkman.Solution.fv445Upper23

open Lean Elab Command in
run_cmd do
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  for (name, _) in (← getEnv).constants.toList do
    unless Name.isPrefixOf `VertexFolkman name do continue
    for dep in ← collectAxioms name do
      unless allowed.contains dep do
        throwError "{name} depends on {dep}"
    count := count + 1
  logInfo m!"Audited {count} declarations under VertexFolkman"
