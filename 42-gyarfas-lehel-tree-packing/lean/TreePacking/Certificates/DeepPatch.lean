import TreePacking.Certificates.Deep15
import TreePacking.Certificates.Level15

namespace TreePacking.Catalog.Data

def patchTest (hs : Hosts) (i j : Nat) (ws : List TwoMoves) : Bool :=
  if ws.isEmpty then supports15 i j
  else deepTest hs i j ws && (continuationBits hs ws == 2^235-1)

theorem patchSound {T : Family 15} (I : Input T trees15) (hs : Hosts) (ws : List TwoMoves)
    (ok : patchTest hs (I.id 15) (I.id 13) ws=true)
    (children : ∀ j : Fin hs.size, Allowed (hs.get j) (I.id 11) → Can I 11 (hs.get j)) :
    PacksIntoKn T := by
  unfold patchTest at ok
  split at ok
  · exact order15Pair I ok
  · obtain ⟨v,bits⟩ := Bool.and_eq_true_iff.mp ok
    apply twoMovesSound I hs ws v _ children
    rw [eq_of_beq bits,Nat.testBit_two_pow_sub_one]
    exact decide_eq_true (I.id 11).isLt

end TreePacking.Catalog.Data
