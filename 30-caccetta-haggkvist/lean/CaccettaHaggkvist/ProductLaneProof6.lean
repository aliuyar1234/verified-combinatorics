import CaccettaHaggkvist.BatchScore6

namespace CaccettaHaggkvist.Canon6
open Density FlagCertificate
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private theorem self_rel {n} (G : OrientedGraph n) (x : Fin n) : rel G x x = .z := by
  simp [rel,G.loopless]

private theorem sample_six {n} (G : OrientedGraph n) (a b c d e z : Fin n) :
    sampled G [a,b,c,d,e,z] = make6 (rel G a b) (rel G a c) (rel G a d) (rel G a e) (rel G a z) (rel G b c) (rel G b d) (rel G b e) (rel G b z) (rel G c d) (rel G c e) (rel G c z) (rel G d e) (rel G d z) (rel G e z) := by simp [sampled, make6, rel_rev, self_rel]
def twoKeyLane (f : Nat → Nat → Int) (u : Nat) := f ((u >>> 32)%65536) ((u >>> 64)%256)
private theorem two_key_extract (f : Nat → Nat → Int) (m : Grid) (h : ∀ i j, m i j < 3) :
    twoKeyLane f (laneKey m) = f (left5Key m) (lastKey m) := by
  have a := left3Bound m h
  have b := right3Bound m h
  have c := root2Bound m h
  have d := left4Bound m h
  have e := right4Bound m h
  have f₀ := left5Bound m h
  have g := right5Bound m h
  have v := lastBound m h
  unfold twoKeyLane laneKey
  rw [Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow]
  congr 1 <;> omega

variable (f : Nat → Nat → Int) (raw : Matrix → Int)
variable (hkeys : ∀ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : E,
  let g := make6 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14
  f (left5Key (slot g)) (lastKey (slot g)) = raw g)
private theorem slotBound (g : Matrix) : ∀ i j, slot g i j < 3 := by
  intro i j
  unfold slot; cases cell g i j <;> decide

include hkeys in
private theorem two_key_matrix (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : E) :
    let g := make6 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14
    twoKeyLane f (laneKey (slot g)) = raw g := by
  dsimp only
  rw [two_key_extract _ _ (slotBound _)]
  exact hkeys ..
include hkeys in
private theorem two_key_sample {n} (G : OrientedGraph n) (xs : List (Fin n)) (len : xs.length = 6) :
    twoKeyLane f (laneKey (slot (sampled G xs))) = raw (sampled G xs) := by
  let root (i : Fin 6) := xs[i.val]'(by rw [len]; exact i.isLt)
  have he : (List.finRange 6).map root = xs := by
    apply List.ext_getElem <;> simp [root,len]
  rw [← he]
  change twoKeyLane f (laneKey (slot (sampled G [root 0,root 1,root 2,root 3,root 4,root 5]))) = raw (sampled G [root 0,root 1,root 2,root 3,root 4,root 5])
  exact (sample_six G (root 0) (root 1) (root 2) (root 3) (root 4) (root 5)) ▸ two_key_matrix f raw hkeys ..

include hkeys in
theorem two_key_average {n} (G : OrientedGraph n) (xs : List (Fin n)) (len : xs.length = 6) :
    laneSum laneBase (twoKeyLane f) 720 (fastKeys (slot (sampled G xs))) = symmetricScore raw (sampled G xs) := by
  let root (i : Fin 6) := xs[i.val]'(by rw [len]; exact i.isLt)
  have he : (List.finRange 6).map root = xs := by
    apply List.ext_getElem <;> simp [root,len]
  rw [fastKeys_eq]
  unfold keysOfOrders
  rw [laneSum_evalBase (by decide : 0 < laneBase)]
  · unfold symmetricScore s
    apply congrArg List.sum
    apply List.map_congr_left
    intro p _
    rw [← he, ← grid_move, move_sampled, two_key_sample f raw hkeys]
    exact (perm_moves ..).length_eq.trans (by simp)
  · intro p _
    apply laneBound
    intro i j
    exact slotBound _ _ _


end CaccettaHaggkvist.Canon6
