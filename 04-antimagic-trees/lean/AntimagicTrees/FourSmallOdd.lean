import AntimagicTrees.FourLargeOdd
import AntimagicTrees.FourCompleteRows

namespace AntimagicTrees

def FourSmallCover (q : Nat) : Prop :=
  ∀ gs∈fourProfileTable.map Prod.fst, ∀ p t, t%2=0 → fourFixedSize gs+2*p+3*t=q-1 →
    ∃ R : FourCompleteRow, R.Valid q (fourFullCaps gs p t)

theorem odd_four_branch_zero_of_full_rows {q} (T : FinTree q) (odd : q%2=1)
    (four : T.deg2Count=4) (cover : FourSmallCover q) : ∃ r, 3≤T.deg r ∧ GracefulAt T r := by
  obtain ⟨r,br,⟨L⟩⟩ := four_root_layout T odd four
  exact ⟨r,br,complete_at_physical_layout T r odd L.physical (cover _ L.member)⟩

end AntimagicTrees
