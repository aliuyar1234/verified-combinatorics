import GrahamPebbling.Obstruction

namespace GrahamPebbling

def supportSize {n : Nat} (C : Fin n → Nat) :=
  ((List.finRange n).filter fun v => C v != 0).length

def TwoPebblingAt {n : Nat} (G : FinGraph n) (p : Nat) : Prop :=
  ∀ C r, 2*p - supportSize C + 1 ≤ totalPebbles C → G.RootReachableAt C r 2

theorem violatingPileSupport : supportSize violatingPile = 5 := by decide

theorem lemkeFailsTwoAtEight : ¬ TwoPebblingAt lemke 8 := by
  intro prop
  apply thirteenCannotDeliverTwo
  apply prop
  rw [violatingPileSupport,violatingPileSize]
  decide

end GrahamPebbling
