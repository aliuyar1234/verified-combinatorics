import InducibilityP4.SevenActions
import InducibilityP4.SevenActionChecksCore

namespace InducibilityP4.Seven.ActionChecks

open Data

def tables (t : Nat) : Actions.Tables where
  choose g s := Data.choose t g s % actionCount
  act := Data.act
  allowed := Allowed t

theorem preserve_of_checks (checked : ∀ a : Fin actionCount, Preserve a.val) (t : Nat)
    (g s i j : Nat) (_hg : g ≤ t-1) (hi : (tables t).allowed s i) (hj : (tables t).allowed s j) :
    book.term ((tables t).act ((tables t).choose g s) i) ((tables t).act ((tables t).choose g s) j)
      = book.term i j := by
  let a : Fin actionCount := ⟨Data.choose t g s % actionCount, Nat.mod_lt _ (by decide)⟩
  change book.term (Data.act a.val i) (Data.act a.val j) = book.term i j
  have same : i/128 = j/128 := hi.1.trans hj.1.symm
  by_cases matchBlock : i/128 = actionBlock a
  · have h := checked a ⟨i%128, matchBlock ▸ hi.2.2⟩
        ⟨j%128, (same.symm.trans matchBlock) ▸ hj.2.2⟩
    have ri : 128*actionBlock a+i%128 = i := by rw [← matchBlock]; exact Nat.div_add_mod _ _
    have rj : 128*actionBlock a+j%128 = j := by rw [← matchBlock, same]; exact Nat.div_add_mod _ _
    simpa only [ri,rj] using h
  · have ri : Data.act a i = i := by simp [Data.act, matchBlock]
    have rj : Data.act a j = j := by simp [Data.act, ← same, matchBlock]
    rw [ri,rj]

theorem transpose_of_checks (checked : ∀ b : Fin 21, Symmetric b.val) (t s i j : Nat)
    (hi : (tables t).allowed s i) (hj : (tables t).allowed s j) :
    book.term i j = book.term j i := by
  have same : i/128 = j/128 := hi.1.trans hj.1.symm
  have h := checked ⟨i/128, hi.2.1⟩ ⟨i%128,hi.2.2⟩ ⟨j%128,show j%128 < Data.blockDim (i/128) by rw [same]; exact hj.2.2⟩
  have ri := Nat.div_add_mod i 128
  have rj : 128*(i/128)+j%128 = j := by rw [same]; exact Nat.div_add_mod _ _
  simpa only [ri,rj] using h

end InducibilityP4.Seven.ActionChecks
