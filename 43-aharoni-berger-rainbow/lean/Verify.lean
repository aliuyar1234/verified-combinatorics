import Lean
import AharoniBerger.Solution

#print axioms AharoniBerger.Solution.ab_n0
#print axioms AharoniBerger.Solution.ab_n1
#print axioms AharoniBerger.Solution.ab_n2
#print axioms AharoniBerger.Solution.ab_n3
#print axioms AharoniBerger.Solution.obstruction_two
#print axioms AharoniBerger.Solution.obstruction_three
#print axioms AharoniBerger.Solution.ab_simple_three_by_three
#print axioms AharoniBerger.Solution.ab_n4
#print axioms AharoniBerger.Solution.ab_simple_n4
#print axioms AharoniBerger.Solution.cyclic_board
#print axioms AharoniBerger.Solution.drisko_bipartite
#print axioms AharoniBerger.Solution.drisko_sharp
#print axioms AharoniBerger.Solution.ab_size_sharp
#print axioms AharoniBerger.Solution.ab_two_patterns
#print axioms AharoniBerger.Solution.partial_product
#print axioms AharoniBerger.Solution.bgs_rectangular
#print axioms AharoniBerger.Solution.square_deficiency
#print axioms AharoniBerger.Solution.square_root_rainbow
#print axioms AharoniBerger.Solution.ab_mono
#print axioms AharoniBerger.Solution.ab_greedy
#print axioms AharoniBerger.Solution.safeSlots_two
#print axioms AharoniBerger.Solution.safeSlots_single
#print axioms AharoniBerger.Solution.safeSlots_parallel
#print axioms AharoniBerger.Solution.rainbow_cons
#print axioms AharoniBerger.Solution.rainbow_of_safeSlots
#print axioms AharoniBerger.Solution.rainbow_of_single_hits
#print axioms AharoniBerger.Solution.rainbow_of_reservoir
#print axioms AharoniBerger.Solution.ab_seven_fifths
#print axioms AharoniBerger.Solution.ab_beat_3half
#print axioms AharoniBerger.Solution.SupportKernel.compact
#print axioms AharoniBerger.Solution.SupportKernel.bound
#print axioms AharoniBerger.Solution.SupportKernel.fixed_board_iff
#print axioms AharoniBerger.Solution.SupportKernel.n4_board_iff
#print axioms AharoniBerger.Solution.SupportKernel.n5_board_iff
#print axioms AharoniBerger.Solution.SupportKernel.n6_board_iff
#print axioms AharoniBerger.Incidence.uncover_three_three_four
#print axioms AharoniBerger.Drisko.augment_product
#print axioms AharoniBerger.Balancing.exists_bisection
#print axioms AharoniBerger.Reserve.exists_reserve
#print axioms AharoniBerger.Left.of_shapeGood
#print axioms AharoniBerger.Left.of_supportPatterns
#print axioms AharoniBerger.Left.shapeGood_of_rename
#print axioms AharoniBerger.Shape5.of_max_shape_good
#print axioms AharoniBerger.TwoPatterns.quotas

#print axioms AharoniBerger.Solution.ab_asymptotic
#print axioms AharoniBerger.Solution.ab_all_slopes
#print axioms AharoniBerger.Shape5.of_canonicalPatterns
#print axioms AharoniBerger.Solution.ab_simple_four_four_four_five
#print axioms AharoniBerger.FiveClassify.crossing_of_no_rainbow
#print axioms AharoniBerger.FiveClassify.no_rainbow_iff_crossing
#print axioms AharoniBerger.FiveClassify.canonical_example
#print axioms AharoniBerger.Solution.obstruction_4445
#print axioms AharoniBerger.Solution.rainbow_4455
#print axioms AharoniBerger.Solution.ab_n5
#print axioms AharoniBerger.Solution.ab_simple_n5
#print axioms AharoniBerger.Solution.rainbow_five_of_separated
#print axioms AharoniBerger.SupportStep.step
#print axioms AharoniBerger.Solution.simple_n6_of_pair_support
#print axioms AharoniBerger.LatinSix.simple_board
#print axioms AharoniBerger.Reserve.exists_reserve_pow
#print axioms AharoniBerger.Solution.simple_two_lower
#print axioms AharoniBerger.Solution.simple_three_lower
#print axioms AharoniBerger.Solution.simple_four_lower
#print axioms AharoniBerger.Solution.simple_five_lower
#print axioms AharoniBerger.Solution.simple_six_lower

#print axioms AharoniBerger.Solution.rainbow_six_on_square
#print axioms AharoniBerger.Solution.rainbow_six_of_labels
#print axioms AharoniBerger.Solution.rainbow_six_five_common
#print axioms AharoniBerger.Solution.simple_n6_of_mixed
#print axioms AharoniBerger.Solution.n6_iff_offboard
#print axioms AharoniBerger.SixOffboard.pinned
#print axioms AharoniBerger.Solution.mixed_five_without_triple
#print axioms AharoniBerger.MixedCatalog.simpleCore_facts
#print axioms AharoniBerger.MixedCatalog.mixedCore_facts

#print axioms AharoniBerger.CoverCert.verifyCoverTree_sound
#print axioms AharoniBerger.CoverAnchors.anchored
#print axioms AharoniBerger.CoverOrbitMixed.classified
#print axioms AharoniBerger.CoverOrbitSix.classified
#print axioms AharoniBerger.Solution.rainbow_simple_mixed_five
#print axioms AharoniBerger.Solution.ab_simple_n6
#print axioms AharoniBerger.Solution.ab_n6

open Lean Elab Command in
run_cmd do
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  for (name, _) in (← getEnv).constants.toList do
    unless Name.isPrefixOf `AharoniBerger.Solution name do continue
    count := count + 1
    let deps ← collectAxioms name
    for dep in deps do
      unless allowed.contains dep do
        throwError "{name} depends on {dep}"
    if name.getPrefix != `AharoniBerger.Solution then
      elabCommand (← `(#print axioms $(mkIdent name)))
  logInfo m!"Audited {count} declarations under AharoniBerger.Solution"
