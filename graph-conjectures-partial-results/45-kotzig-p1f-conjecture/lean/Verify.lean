import Lean
import KotzigP1F.Solution

#print axioms KotzigP1F.Solution.p1f_k2

#print axioms KotzigP1F.Solution.fin_onto
#print axioms KotzigP1F.Solution.prime_mul_cancel
#print axioms KotzigP1F.Solution.of_labelled_tours
#print axioms KotzigP1F.Solution.hamilton_of_connected
#print axioms KotzigP1F.Solution.hamilton_of_tour
#print axioms KotzigP1F.Solution.verifyP1F_of_checks
#print axioms KotzigP1F.Solution.verifyP1F_sound
#print axioms KotzigP1F.Solution.p1f_k4
#print axioms KotzigP1F.Solution.p1f_k6
#print axioms KotzigP1F.Solution.p1f_k8
#print axioms KotzigP1F.Solution.p1f_k16
#print axioms KotzigP1F.Solution.p1f_gk_prime
#print axioms KotzigP1F.Solution.p1f_ga_prime
#print axioms KotzigP1F.Solution.fixed_three

#print axioms KotzigP1F.Solution.Cyclic.excludes_negation
#print axioms KotzigP1F.Solution.Cyclic.open_order_multiplier

open Lean Elab Command in
run_cmd do
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  for (name, _) in (← getEnv).constants.toList do
    unless Name.isPrefixOf `KotzigP1F.Solution name do continue
    count := count + 1
    let deps ← collectAxioms name
    for dep in deps do
      unless allowed.contains dep do
        throwError "{name} depends on {dep}"
    if name.getPrefix != `KotzigP1F.Solution then
      elabCommand (← `(#print axioms $(mkIdent name)))
  logInfo m!"Audited {count} declarations under KotzigP1F.Solution"
