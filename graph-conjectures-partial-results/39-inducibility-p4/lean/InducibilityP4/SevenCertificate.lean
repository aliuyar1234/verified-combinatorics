import InducibilityP4.SevenActionChecks
import InducibilityP4.SevenBookReach
import InducibilityP4.SevenChecked
import InducibilityP4.SevenTally
import InducibilityP4.SevenConclusion

namespace InducibilityP4.Seven
open Flags

private theorem scaled : Target_InducibilityP4_AllOrders (64551166987196613*320) (10^20) := by
  apply SevenObjective.upper_of_catalogue_correction (by decide) (fun {n} (G : FinGraph n) => correction Data.book G)
  · intro n m G f xs
    exact correction_map Data.book G f xs
  · intro n G
    apply correction_nonneg Data.book Data.squares Data.squares_valid Data.square_matrices
    intro t ht R L hR hL
    rcases ht with rfl|rfl|rfl
    · exact reachable ActionChecks.laws1 G R L hR hL
    · exact reachable ActionChecks.laws3 G R L hR hL
    · exact reachable ActionChecks.laws5 G R L hR hL
  · intro G
    apply SevenObjective.sym_of_on_permutations
    intro xs hp
    exact correction_complement ActionChecks.laws1 ActionChecks.laws3 ActionChecks.laws5 G xs
      (hp.nodup_iff.mpr (List.nodup_finRange 7)) (hp.length_eq.trans List.length_finRange)
  · intro i
    let G := Canon.hosts7.host i
    have h := Hosts.checked i
    change 144 * (10^20 : Int) * Hosts.paths G +
      symmetrize (Canon.orders 7) (correction Data.book G) (List.finRange 7) ≤ _
    rw [tally ActionChecks.laws1 ActionChecks.laws3 ActionChecks.laws5]
    change Hosts.value G ≤ 35 * 64551166987196613 * 320 at h
    omega

/-- The integer square certificate on the 522 complement classes bounds all graph orders. -/
theorem upper : Target_InducibilityP4_AllOrders 64551166987196613 312500000000000000 := by
  refine ⟨by decide, ?_⟩
  intro n G
  have h := scaled.2 n G
  change 320 * 312500000000000000 * (12*G.p4DirectedCount) ≤
    320 * 64551166987196613 * n^4 at h
  apply Nat.le_of_mul_le_mul_left (c := 320)
  · simpa only [Nat.mul_assoc] using h
  · decide

end InducibilityP4.Seven
