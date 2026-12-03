import Lean
import Tihany.Solution

#print axioms Tihany.Solution.tihany_22
#print axioms Tihany.Solution.split_of_two_cliques
#print axioms Tihany.Solution.tihany_44_withK4
#print axioms Tihany.Solution.tihany_44_withK5
#print axioms Tihany.Solution.tihany_36_withK6
#print axioms Tihany.Solution.exists_critical_on
#print axioms Tihany.Solution.critical_neighbor_colors
#print axioms Tihany.Solution.critical_min_degree
#print axioms Tihany.Solution.critical_coloring
#print axioms Tihany.Solution.critical_no_cut
#print axioms Tihany.Solution.triangle_free_split_three
#print axioms Tihany.Solution.tihany_33
#print axioms Tihany.Solution.CliqueMap
#print axioms Tihany.Solution.InImage
#print axioms Tihany.Solution.joined_clique
#print axioms Tihany.Solution.smaller_clique
#print axioms Tihany.Solution.clique_complement_colors
#print axioms Tihany.Solution.split_of_maximum_clique
#print axioms Tihany.Solution.withoutVertex
#print axioms Tihany.Solution.CriticalOn
#print axioms Tihany.Solution.k4_free_split_three
#print axioms Tihany.Solution.fin_injection_bound
#print axioms Tihany.Solution.split_with_extra_color
#print axioms Tihany.Solution.tihany_35
#print axioms Tihany.Solution.tihany_44_reduction
#print axioms Tihany.Solution.tihany_36_reduction
#print axioms Tihany.Solution.IndependenceAtMost
#print axioms Tihany.Solution.split_of_independence_bound
#print axioms Tihany.Solution.split_of_sparse_boundary
#print axioms Tihany.Solution.obstruction_36_at_clique_four
#print axioms Tihany.Solution.order_at_least_twenty_four_36
#print axioms Tihany.Solution.order_from_colored_block
#print axioms Tihany.Solution.five_clique_of_common_edge
#print axioms Tihany.Solution.InsideWalk
#print axioms Tihany.Solution.kempe_common_neighbors
#print axioms Tihany.Solution.order_at_least_twenty_five_36
#print axioms Tihany.Solution.DoubleCriticalSix
#print axioms Tihany.Solution.double_critical_six_iff
#print axioms Tihany.Solution.edge_deletion_lower_six
#print axioms Tihany.Solution.tihany_25_reduction
#print axioms Tihany.Solution.commonNeighborhood
#print axioms Tihany.Solution.generalized_odd_wheel_split
#print axioms Tihany.Solution.locally_bipartite_of_tihany_44_counterexample
#print axioms Tihany.Solution.antineighborhood_44
#print axioms Tihany.Solution.closed_neighborhood_44
#print axioms Tihany.Solution.split_symm
#print axioms Tihany.Solution.triangle_link_bipartite_36
#print axioms Tihany.Solution.edge_link_bipartite_25
#print axioms Tihany.Solution.reuse_palette
#print axioms Tihany.Solution.odd_palette
#print axioms Tihany.Solution.common_neighbor_each_color
#print axioms Tihany.Solution.sevenAntiholeEdge
#print axioms Tihany.Solution.split_of_seven_antihole
#print axioms Tihany.Solution.tihany_44_local_reduction

#print axioms Tihany.Solution.split_of_joined_palette
#print axioms Tihany.Solution.clique_antihole_split
#print axioms Tihany.Solution.split_of_exact_neighborhood

-- Include generated constructors, eliminators and elaborator auxiliary
-- declarations under the solution namespace in the same dependency check.
open Lean Elab Command in
run_cmd do
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  for (name, _) in (← getEnv).constants.toList do
    unless Name.isPrefixOf `Tihany.Solution name do continue
    count := count + 1
    let deps ← collectAxioms name
    for dep in deps do
      unless allowed.contains dep do
        throwError "{name} depends on {dep}"
    if name.getPrefix != `Tihany.Solution then
      elabCommand (← `(#print axioms $(mkIdent name)))
  logInfo m!"Audited {count} declarations under Tihany.Solution"
