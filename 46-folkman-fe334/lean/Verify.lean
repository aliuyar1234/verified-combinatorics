import Lean
import Folkman.Solution

#print axioms Folkman.Solution.folkman_lower_5

#print axioms Folkman.Solution.Punctured.candidate_k4Free
#print axioms Folkman.Solution.Punctured.template_forces_triangle
#print axioms Folkman.Solution.Punctured.upper656_of_rigidCore

#print axioms Folkman.Solution.Punctured.rigidCore_of_integerCertificate
#print axioms Folkman.Solution.Punctured.upper656_of_integerCertificate
#print axioms Folkman.Solution.Punctured.milestones_of_integerCertificate

#print axioms Folkman.Solution.Punctured.coordinates_eq_construction
#print axioms Folkman.Solution.Punctured.steps_eq_construction

#print axioms Folkman.Solution.Punctured.apexNeighbors_eq_construction

#print axioms Folkman.Solution.fe334_record
#print axioms Folkman.Solution.fe334_record_of_matrixBound
#print axioms Folkman.Solution.fe334_milestones_of_matrixBound
#print axioms Folkman.Solution.RoundTwo.Basis.right_inverse
#print axioms Folkman.Solution.RoundTwo.candidate_k4Free
#print axioms Folkman.Solution.RoundTwo.graph_triangle_expands
#print axioms Folkman.Solution.RoundTwo.weights_cover_representatives
#print axioms Folkman.Solution.RoundTwo.integerCertificate_of_matrixBound
#print axioms Folkman.Solution.RoundTwo.milestones_of_integerCertificate
#print axioms Folkman.Solution.Gram.lower_of_factor
#print axioms Folkman.Solution.Gram.transform_form
#print axioms Folkman.Solution.Phase.shift_table
#print axioms Folkman.Solution.Phase.shift_bilinear_error
#print axioms Folkman.Solution.Gram.gram_row_of_packed
#print axioms Folkman.Solution.RoundTwo.total_base_edges
#print axioms Folkman.Solution.RoundTwo.total_base_triangles

open Lean Elab Command in
run_cmd do
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  for (name, _) in (← getEnv).constants.toList do
    let publicName := (privateToUserName? name).getD name
    unless Name.isPrefixOf `Folkman.Solution publicName do continue
    count := count + 1
    let deps ← collectAxioms name
    for dep in deps do
      unless allowed.contains dep do
        throwError "{name} depends on {dep}"

  logInfo m!"Audited {count} declarations under Folkman.Solution"
