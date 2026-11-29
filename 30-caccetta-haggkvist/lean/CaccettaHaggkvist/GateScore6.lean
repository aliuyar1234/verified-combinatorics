import CaccettaHaggkvist.GateLookup6
import CaccettaHaggkvist.LinearTags6

namespace CaccettaHaggkvist.Canon6
open Flag6Data
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private theorem smallChecked : everyNat 32 (fun a => everyNat 32 (fun b =>
    decide (smallDot a b = gram0.dot 0 (index0 a) (index0 b)))) = true := by decide +kernel

private theorem fourChecked : everyNat 1024 (fun c =>
    live4.testBit c || decide (dimension4 c = 0)) = true := by decide +kernel

private theorem rep5Live : everyNat 317 (fun i => live5.testBit (repCode5 i)) = true := by decide +kernel

private theorem fastLin_eq (e v : Nat) : fastLin e v = cachedLin e v := by
  unfold fastLin cachedLin
  split
  · rename_i h
    by_cases z : fiveIndex e = 0
    · simp [z]
    · have tags := everyNat_spec tagChecked e h.1
      simp [tagOK,z] at tags
      have live := everyNat_spec rep5Live _ tags.1
      rw [tags.2] at live
      simp [live,z]
  · rfl

private theorem gatedKeys_eq (a b t c d e f v : Nat) (ha : a<32) (hb : b<32)
    (ht : t<4) (hc : c<1024) : gatedKeys a b t c d e f v = cachedFromKeys a b t c d e f v := by
  have sm := of_decide_eq_true (everyNat_spec (everyNat_spec smallChecked a ha) b hb)
  have two : (if t < 2 then gram2.dot t (index2 c) (index2 d) else 0) =
      gram2.dot t (index2 c) (index2 d) := by
    split
    · rfl
    · rename_i h
      have z : dimension2 t = 0 := by
        rcases (show t=2 ∨ t=3 by omega) with rfl | rfl <;> decide
      exact (inactive2 z _ _).symm
  have four : (if live4.testBit c then gram4.dot c (index4 e) (index4 f) else 0) =
      gram4.dot c (index4 e) (index4 f) := by
    cases h : live4.testBit c with
    | true => rfl
    | false =>
      have z := everyNat_spec fourChecked c hc
      have hz : dimension4 c = 0 := by simpa [h] using z
      exact (inactive4 hz _ _).symm
  simp only [gatedKeys, cachedFromKeys, sm, two, four, fastLin_eq]

private theorem fastLane_eq (u : Nat) : fastLane u = checkedLane u := by
  unfold fastLane
  rw [gatedKeys_eq _ _ _ _ _ _ _ _ (Nat.mod_lt _ (by decide))
    (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))]
  simp only [checkedLane, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]

theorem gatedScore_eq (g : Matrix) : gatedScore g = classScore g := by
  have h : fastLane = checkedLane := funext fastLane_eq
  simp only [gatedScore, classScore, h]

end CaccettaHaggkvist.Canon6
