import InducibilityP4.SevenActionChecksBits
import InducibilityP4.SevenActionChecksCore
import InducibilityP4.SevenActionChecksFast

namespace InducibilityP4.Seven.ActionChecks

/-- Each condition is evaluated on one labeled flag. -/
def MaskOK (t r width m : Nat) : Prop :=
  let s := m % 2^(t*(t-1)/2)
  let col := Data.tag t m
  let applyAction (g : Nat) := Data.act (Data.choose t g s % Data.actionCount) col
  Allowed t s col ∧
    (∀ i : Fin (t-1), Data.tag t (Actions.swapMask (t+r) i.val m) = applyAction i.val) ∧
    (∀ i : Fin (r-1), Data.tag t (Actions.swapMask (t+r) (t+i.val) m) = col) ∧
    Data.tag t ((2^width-1)-m) = applyAction (t-1)

instance (t r w m) : Decidable (MaskOK t r w m) := by unfold MaskOK; infer_instance

/-- The five-root lookup uses prechecked blocks of sixteen pages. -/
def Fast5 (m : Nat) : Prop :=
  let s := m%1024
  let col := fasttag5 m
  let applyAction (g : Nat) := Data.act (fastchoose5 (1024*g+s) % 66) col
  (col/128 = fasttag5 s /128 ∧ col/128 < 21 ∧ col%128 < Data.blockDim (col/128)) ∧
    (∀ i : Fin 4, fasttag5 (Actions.swapMask 6 i.val m) = applyAction i.val) ∧
    fasttag5 (32767-m) = applyAction 4

instance (m) : Decidable (Fast5 m) := by unfold Fast5; infer_instance

theorem Fast5.sound {m : Nat} (h : Fast5 m) : MaskOK 5 1 15 m := by
  simp only [Fast5,fasttag5_eq,fastchoose5_eq] at h
  exact ⟨h.1,h.2.1,(fun i => Fin.elim0 i),h.2.2⟩

end InducibilityP4.Seven.ActionChecks
