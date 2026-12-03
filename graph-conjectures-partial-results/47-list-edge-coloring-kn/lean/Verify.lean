import Lean
import ListEdgeKn.Solution

#print axioms ListEdgeKn.Solution.lec_k2
#print axioms ListEdgeKn.Solution.lineCoefficient_four
#print axioms ListEdgeKn.Solution.lineCoefficient_six
#print axioms ListEdgeKn.Solution.lec_k4
#print axioms ListEdgeKn.Solution.lec_k6
#print axioms ListEdgeKn.Solution.coloring_sum_six
#print axioms ListEdgeKn.Solution.alon_tarsi_kn
#print axioms ListEdgeKn.Solution.alon_tarsi_mod
#print axioms ListEdgeKn.Solution.alon_tarsi_coloring_sum
#print axioms ListEdgeKn.Solution.alon_tarsi_signed
#print axioms ListEdgeKn.Solution.coefficient_of_coloring_sum
#print axioms ListEdgeKn.Solution.Sieve.signed_stabilizer_sieve
#print axioms ListEdgeKn.Solution.closed_set_doubles
#print axioms ListEdgeKn.Solution.fixed_vertices_bound
#print axioms ListEdgeKn.Solution.Interpolation.palette_probe
#print axioms ListEdgeKn.Solution.Interpolation.tensor_probe
#print axioms ListEdgeKn.Solution.Interpolation.grid_probe
#print axioms ListEdgeKn.Solution.Interpolation.read_coefficient
#print axioms ListEdgeKn.Solution.Interpolation.color_from_coefficient
#print axioms ListEdgeKn.Solution.Interpolation.signed_grid_identity
#print axioms ListEdgeKn.Solution.Interpolation.difference_moments
#print axioms ListEdgeKn.Solution.Interpolation.canonical_moments
#print axioms ListEdgeKn.Solution.Interpolation.factorial_nonzero

open Lean Elab Command in
run_cmd do
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  for (name, _) in (← getEnv).constants.toList do
    unless Name.isPrefixOf `ListEdgeKn.Solution name do continue
    count := count + 1
    let deps ← collectAxioms name
    for dep in deps do
      unless allowed.contains dep do
        throwError "{name} depends on {dep}"
    if name.getPrefix != `ListEdgeKn.Solution then
      elabCommand (← `(#print axioms $(mkIdent name)))
  logInfo m!"Audited {count} declarations under ListEdgeKn.Solution"
