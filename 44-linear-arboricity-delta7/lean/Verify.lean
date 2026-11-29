import Lean
import LinearArboricity.Solution

#print axioms LinearArboricity.Solution.emptyGraph_isLinearForest
#print axioms LinearArboricity.Solution.lac_delta1
#print axioms LinearArboricity.Solution.restrictDecomposition
#print axioms LinearArboricity.Solution.regularReduction
#print axioms LinearArboricity.Solution.delta7_iff_regular
#print axioms LinearArboricity.Solution.bipartite_regular_reduction
#print axioms LinearArboricity.Solution.triangleFree_regular_reduction
#print axioms LinearArboricity.Solution.k4Free_regular_reduction
#print axioms LinearArboricity.Solution.class1_regular_reduction
#print axioms LinearArboricity.Solution.pathLabel_forest
#print axioms LinearArboricity.Solution.lac_square_eight_colorable
#print axioms LinearArboricity.Solution.cliqueEight_lac
#print axioms LinearArboricity.Solution.cliqueEight_class1
#print axioms LinearArboricity.Solution.no_fixed_pair_repair
#print axioms LinearArboricity.Solution.extendAtLowDegree
#print axioms LinearArboricity.Solution.lac_twoDegenerate
#print axioms LinearArboricity.Solution.Segments.join
#print axioms LinearArboricity.Solution.Segments.alone
#print axioms LinearArboricity.Solution.Segments.endpointPair
#print axioms LinearArboricity.Solution.Segments.attachStar
#print axioms LinearArboricity.Solution.selectSpokes
#print axioms LinearArboricity.Solution.lac_delta4

#print axioms LinearArboricity.Solution.minimumWitness
#print axioms LinearArboricity.Solution.cycle_indices
#print axioms LinearArboricity.Solution.cycle_neighbours
#print axioms LinearArboricity.Solution.FactorProof.colorRelation
#print axioms LinearArboricity.Solution.GirthProof.hitFibers
#print axioms LinearArboricity.Solution.lac_bipartite_acyclic_core
#print axioms LinearArboricity.Solution.haxell_independent_transversal
#print axioms LinearArboricity.Solution.bipartite_edgeColorable

#print axioms LinearArboricity.Solution.regular_neighbor_permutation
#print axioms LinearArboricity.Solution.lac_delta3
#print axioms LinearArboricity.Solution.lac_delta7_class1_girth40
#print axioms LinearArboricity.Solution.lac_delta7_bipartite_girth40

#print axioms LinearArboricity.Solution.edgeNeighborhood_transversal
#print axioms LinearArboricity.Solution.degree_two_factorization
#print axioms LinearArboricity.Solution.lac_ordered
#print axioms LinearArboricity.Solution.CubicProof.peel
#print axioms LinearArboricity.Solution.FiveProof.splitSix
#print axioms LinearArboricity.Solution.lac_delta7_five
#print axioms LinearArboricity.Solution.lac_delta7_bipartite_girth25
#print axioms LinearArboricity.Solution.lac_delta7_class1_girth25
#print axioms LinearArboricity.Solution.lac_delta7_bipartite_girth39
#print axioms LinearArboricity.Solution.lac_delta7_class1_girth39
#print axioms LinearArboricity.Solution.lac_delta7_factor_girth26
#print axioms LinearArboricity.Solution.lac_delta7_matching_girth26
#print axioms LinearArboricity.Solution.spaced_cycle_cuts
#print axioms LinearArboricity.Solution.ReserveProof.reserve
#print axioms LinearArboricity.Solution.lac_delta7_girth_record

open Lean Elab Command in
run_cmd do
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  for (name, _) in (← getEnv).constants.toList do
    unless Name.isPrefixOf `LinearArboricity.Solution name do continue
    count := count + 1
    let deps ← collectAxioms name
    for dep in deps do
      unless allowed.contains dep do
        throwError "{name} depends on {dep}"
    if name.getPrefix != `LinearArboricity.Solution then
      elabCommand (← `(#print axioms $(mkIdent name)))
  logInfo m!"Audited {count} declarations under LinearArboricity.Solution"
