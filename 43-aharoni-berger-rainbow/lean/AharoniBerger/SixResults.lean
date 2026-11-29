import AharoniBerger.SixOffboard
import AharoniBerger.SixBoard
import AharoniBerger.SixMixed
import AharoniBerger.MixedRepresentatives

namespace AharoniBerger.Solution

/-- The uniform simple target follows from the off-board mixed assertion alone. -/
theorem simple_n6_of_mixed (h : SixMixed.SimpleMixed) : Target_AB_Simple_n6 :=
  SixMixed.reduce rainbow_six_on_square h

/-- The proposed triple-edge criterion already fails on six vertices per shore. -/
theorem mixed_five_without_triple :
    ∃ rows : MixedCatalog.Family, rows.map List.length = [5,5,5,5,6] ∧
      (∀ r ∈ rows, (r.map Prod.fst).Nodup ∧ (r.map Prod.snd).Nodup) ∧
      (¬ MixedCatalog.Rainbow [] [] rows) ∧
      ∀ e ∈ (rows.take 4).flatten, ((rows.take 4).filter (·.contains e)).length ≤ 2 := by
  let f := MixedCatalog.mixedCore4
  obtain ⟨no,_,sizes,inj⟩ := MixedCatalog.mixedCore_facts f (by decide)
  exact ⟨f,sizes,inj,no,by decide⟩

end AharoniBerger.Solution
