import InducibilityP4.SevenBookActions

namespace InducibilityP4.Seven.ActionChecks

open Data

/-- The reachable columns of each root graph share a matrix block. -/
def Allowed (t s i : Nat) : Prop :=
  i/128 = Data.tag t s / 128 ∧ i/128 < 21 ∧ i%128 < blockDim (i/128)

instance (t s i) : Decidable (Allowed t s i) := by unfold Allowed; infer_instance

/-- Action preservation is only needed on the single block moved by the action. -/
def Preserve (a : Nat) : Prop :=
  let b := actionBlock a
  ∀ i j : Fin (blockDim b),
    book.term (Data.act a (128*b+i.val)) (Data.act a (128*b+j.val)) =
      book.term (128*b+i.val) (128*b+j.val)

def Symmetric (b : Nat) : Prop :=
  ∀ i j : Fin (blockDim b), book.term (128*b+i.val) (128*b+j.val) =
    book.term (128*b+j.val) (128*b+i.val)

instance (a) : Decidable (Preserve a) := by unfold Preserve; infer_instance
instance (b) : Decidable (Symmetric b) := by unfold Symmetric; infer_instance

end InducibilityP4.Seven.ActionChecks
