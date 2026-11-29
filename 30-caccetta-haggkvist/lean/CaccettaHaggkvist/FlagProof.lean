import CaccettaHaggkvist.FlagFlow

namespace CaccettaHaggkvist.FlagCertificate
open Density

theorem certified_bound (adjusted_lt : ∀ g : G5, bad g = false → adjusted g < 0) : Target_CH_Oriented 3419 10000 := by
  intro n
  refine Nat.strongRecOn n ?_
  intro n ih hn G hdeg
  apply Classical.byContradiction
  intro hfree
  let l := List.finRange n
  have hl : l ≠ [] := by
    intro h
    have hh := congrArg List.length h
    simp [l] at hh
    omega
  have hnneg : 0 ≤ total l (fun a b c d e => raw (sample G a b c d e)) :=
    raw_nonneg G hdeg hfree ih
  have hneg : total l (fun a b c d e => adjusted (sample G a b c d e)) < 0 := by
    apply s_neg_of l hl; intro a
    apply s_neg_of l hl; intro b
    apply s_neg_of l hl; intro c
    apply s_neg_of l hl; intro d
    apply s_neg_of l hl; intro e
    exact adjusted_lt _ (bad_sample G hfree a b c d e)
  simp only [adjusted, total_add, total_neg, sample_swap0, sample_swap1, sample_swap2,
    sample_swap3] at hneg
  have h0 := exchange0 l (fun a b c d e => flow0 (sample G a b c d e))
  have h1 := exchange1 l (fun a b c d e => flow1 (sample G a b c d e))
  have h2 := exchange2 l (fun a b c d e => flow2 (sample G a b c d e))
  have h3 := exchange3 l (fun a b c d e => flow3 (sample G a b c d e))
  omega

end CaccettaHaggkvist.FlagCertificate
