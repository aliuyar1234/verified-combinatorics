import CaccettaHaggkvist.Solution
import CaccettaHaggkvist.WitnessProducts6

open CaccettaHaggkvist
example : Target_CH_Oriented 3419 10000 := Solution.ch_oriented_record
example : Target_Beat_HKN2017 := Solution.beat_hkn2017
example : Target_CH_Digraph 3419 10000 := Solution.ch_digraph_record
#print axioms Solution.ch_oriented_record
#print axioms Solution.beat_hkn2017
#print axioms Solution.ch_digraph_record

#print axioms Density.weighted_regularize
#print axioms Density.signed_degree_sum
#print axioms Density.weighted_CH_of_regular_witness
#print axioms Density.regular_witness_implies_target

example : Target_CH_Oriented 13551 40000 := Solution.ch_oriented_record_6
example : ∃ p q : Nat, 0 < q ∧ 10000 * p < 3388 * q ∧ Target_CH_Oriented p q :=
  Solution.beat_volec2014
example : Target_CH_Digraph 13551 40000 := Solution.ch_digraph_record_6
#print axioms Canon6.weighted_six
#print axioms Solution.ch_oriented_record_6
#print axioms Solution.beat_volec2014
#print axioms Solution.ch_digraph_record_6

-- The independent Python maximum uses the same score, divided by 5!.
example : Canon6.repCode 6 6582 = 7174453 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
example : Canon6.recordGate (Canon6.tables.rep 6 6582) =
    120 * (-19795229696110170704686 : Int) := by decide +kernel

example : Target_CH_Oriented 1453 4292 := Solution.ch_oriented_record_alltime
example : ∃ p q : Nat, 0 < q ∧ 100000 * p < 33859 * q ∧ Target_CH_Oriented p q :=
  Solution.beat_volec_unpublished
example : Target_CH_Digraph 1453 4292 := Solution.ch_digraph_record_alltime
example {n : Nat} (G : OrientedGraph n) (free : ¬G.HasDirectedTriangle)
    (w : Fin n → Nat) (pos : 0 < ((List.finRange n).map w).sum) :
    ∃ v, 0 < w v ∧ 4292 * (((List.finRange n).filter (G.arc v)).map w).sum <
      1453 * ((List.finRange n).map w).sum := Canon6.weighted_six G free w pos
#print axioms Solution.ch_oriented_record_alltime
#print axioms Solution.beat_volec_unpublished
#print axioms Solution.ch_digraph_record_alltime

#print axioms Density.witnessedTerm_sum
#print axioms Density.witnessedSquare3
#print axioms Density.witnessedSquare1
#print axioms Density.doubleWitnessedSquare2
#print axioms Density.tripleWitnessedSquare1
#print axioms Density.witnessedProduct1
#print axioms Density.witnessedProduct2
#print axioms Density.witnessedProduct3
#print axioms Density.witnessedProduct4
