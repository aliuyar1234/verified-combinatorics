import CaccettaHaggkvist.ProductKernel6
import CaccettaHaggkvist.ClassChecks6
import CaccettaHaggkvist.ClassScore6
import CaccettaHaggkvist.Canon6Checked

namespace CaccettaHaggkvist.Canon6
open Density Flag6Data

theorem regular_witness_six : RegularWitnessBound thresholdP thresholdQ := by
  intro n hn G free reg witness
  let l := List.finRange n
  have base : 0 ≤ sampleTotal l (fun xs => score (sampled G xs)) := by
    unfold sampleTotal score rawScore
    rw [total6_add, total6_mul]
    exact Int.add_nonneg (Int.mul_nonneg (by omega) (gram_nonneg G l gramFeatures))
      (linear_nonneg G linearFeatures reg witness)
  have extra := productScore_nonneg G witness
  have hnneg : 0 ≤ sampleTotal l (fun xs => recordScore (sampled G xs)) := by
    unfold sampleTotal recordScore
    rw [total6_add,total6_mul,total6_mul]
    exact Int.add_nonneg (Int.mul_nonneg (by omega) base) (Int.mul_nonneg (by decide) extra)
  have hpos := total_symmetric_nonnegative G recordScore l hnneg
  have ne : l ≠ [] := by
    intro he
    have := congrArg List.length he
    simp [l] at this
    omega
  apply (Int.not_lt.mpr hpos)
  apply total6_neg l ne
  intro a b c d e z
  let xs := [a,b,c,d,e,z]
  obtain ⟨w,i,hi,hrep⟩ := canonical_sample G free tables (by rfl) (by decide) checked xs (Nat.le_refl 6)
  change sampled G (moves w xs) = tables.rep 6 i at hrep
  have h := negative_classes i hi
  rw [← hrep, record_gate_sample G _ ((perm_moves w xs).length_eq.trans (by rfl)),
    symmetric_moves G _ w xs (by rfl)] at h
  exact h

theorem certified_six : Target_CH_Oriented thresholdP thresholdQ :=
  regular_witness_implies_target (by decide) regular_witness_six

theorem weighted_six {n : Nat} (G : OrientedGraph n) (free : ¬G.HasDirectedTriangle)
    (w : Fin n → Nat) (pos : 0 < ((List.finRange n).map w).sum) :
    ∃ v, 0 < w v ∧ thresholdQ * (((List.finRange n).filter (G.arc v)).map w).sum <
      thresholdP * ((List.finRange n).map w).sum :=
  weighted_CH_of_regular_witness (by decide) regular_witness_six G free w pos

end CaccettaHaggkvist.Canon6
