import CaccettaHaggkvist.LaneLookupBase6
import CaccettaHaggkvist.BatchWeightsChecked6

namespace CaccettaHaggkvist.Canon6
open FlagCertificate Density Flag6Data
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def make6 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : E) : Matrix := [
    [.z,x0,x1,x2,x3,x4],
    [(x0).rev,.z,x5,x6,x7,x8],
    [(x1).rev,(x5).rev,.z,x9,x10,x11],
    [(x2).rev,(x6).rev,(x9).rev,.z,x12,x13],
    [(x3).rev,(x7).rev,(x10).rev,(x12).rev,.z,x14],
    [(x4).rev,(x8).rev,(x11).rev,(x13).rev,(x14).rev,.z]]
private theorem self_rel {n} (G : OrientedGraph n) (x : Fin n) : rel G x x = .z := by
  simp [rel,G.loopless]

private theorem sample_six {n} (G : OrientedGraph n) (a b c d e z : Fin n) :
    sampled G [a,b,c,d,e,z] = make6 (rel G a b) (rel G a c) (rel G a d) (rel G a e) (rel G a z) (rel G b c) (rel G b d) (rel G b e) (rel G b z) (rel G c d) (rel G c e) (rel G c z) (rel G d e) (rel G d z) (rel G e z) := by simp [sampled, make6, rel_rev, self_rel]
def fromKeys (a b t c d e f v : Nat) : Int :=
  (120*thresholdQ : Nat) * (gram0.dot 0 (index0 a) (index0 b) +
    gram2.dot t (index2 c) (index2 d) + gram4.dot c (index4 e) (index4 f)) +
    linAt e v

def laneEval (u : Nat) : Int :=
  let left3 := u%32
  let u := u/32
  let right3 := u%32
  let u := u/32
  let root2 := u%4
  let u := u/4
  let left4 := u%1024
  let u := u/1024
  let right4 := u%1024
  let u := u/1024
  let left5 := u%65536
  let u := u/65536
  let right5 := u%65536
  let u := u/65536
  let last := u%256
  fromKeys left3 right3 root2 left4 right4 left5 right5 last
private theorem digitHead {b x} (hx : x < b) (y : Nat) : (x+b*y)%b = x := by
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]

private theorem digitTail {b x} (hx : x < b) (y : Nat) : (x+b*y)/b = y := by
  rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hx, Nat.zero_add]

theorem eval_keys (m : Grid) (h : ∀ i j, m i j < 3) : laneEval (laneKey m) =
    fromKeys (left3Key m) (right3Key m) (root2Key m) (left4Key m) (right4Key m) (left5Key m) (right5Key m) (lastKey m) := by
  simp only [laneEval, laneKey, digitHead (left3Bound m h),
    digitTail (left3Bound m h),
    digitHead (right3Bound m h),
    digitTail (right3Bound m h),
    digitHead (root2Bound m h),
    digitTail (root2Bound m h),
    digitHead (left4Bound m h),
    digitTail (left4Bound m h),
    digitHead (right4Bound m h),
    digitTail (right4Bound m h),
    digitHead (left5Bound m h),
    digitTail (left5Bound m h),
    digitHead (right5Bound m h),
    digitTail (right5Bound m h),
    digitHead (lastBound m h),
    digitTail (lastBound m h)]
private theorem slotBound (g : Matrix) : ∀ i j, slot g i j < 3 := by
  intro i j
  unfold slot; cases cell g i j <;> decide

private theorem congrTwo (f : α → β → γ) {a b : α} {x y : β}
    (h : a=b) (e : x=y) : f a x = f b y := by cases h; cases e; rfl

attribute [local irreducible] gram0 gram2 gram4 index0 index2 index4 fiveIndex linearFeatures thresholdP thresholdQ linValue score fromKeys
private theorem linear_keys (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : E) :
    linAt (left5Key (slot (make6 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14))) (lastKey (slot (make6 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14))) =
      linScore linearFeatures thresholdP thresholdQ (make6 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14) := by
  let u : List E := [x0,x1,x2,x3,x5,x6,x7,x9,x10,x12]
  let v : List E := [x4,x8,x11,x13,x14]
  change linAt (pack u) (pack v) = _
  have hu : unpack 10 (pack u) = u := unpack_pack u
  have hv : unpack 5 (pack v) = v := unpack_pack v
  let stem := make5 x0 x1 x2 x3 x5 x6 x7 x9 x10 x12
  have hp : key5 stem = pack u := rfl
  unfold linAt
  by_cases h : fiveIndex (pack u) = 0
  · rw [if_pos h]
    change 0 = linValue linearFeatures thresholdP thresholdQ stem _ _
    obtain ⟨hd, hw⟩ := Flag6Data.zero_rows stem (by rwa [hp])
    simp [linValue, hd, hw, s]
  · rw [if_neg h, hu, hv]
    unfold linScore
    apply congrTwo (linValue linearFeatures thresholdP thresholdQ stem)
    · funext i; rcases i with ⟨i,hi⟩
      match i with
      | 0 | 1 | 2 | 3 | 4 => rfl
      | k+5 => omega
    · funext i; rcases i with ⟨i,hi⟩
      have revF (e : E) : (e == .b) = (e.rev == .f) := by cases e <;> rfl
      match i with
      | 0 => exact revF x4
      | 1 => exact revF x8
      | 2 => exact revF x11
      | 3 => exact revF x13
      | 4 => exact revF x14
      | k+5 => omega

private theorem eval_matrix (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : E) :
    laneEval (laneKey (slot (make6 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14))) = Flag6Data.score (make6 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14) := by
  rw [eval_keys _ (slotBound _)]
  unfold fromKeys Flag6Data.score rawScore
  apply congrTwo Int.add
  · rfl
  · exact linear_keys ..

theorem eval_sample {n} (G : OrientedGraph n) (xs : List (Fin n)) (len : xs.length = 6) :
    laneEval (laneKey (slot (sampled G xs))) = Flag6Data.score (sampled G xs) := by
  let root (i : Fin 6) := xs[i.val]'(by rw [len]; exact i.isLt)
  have he : (List.finRange 6).map root = xs := by
    apply List.ext_getElem <;> simp [root,len]
  rw [← he]
  change laneEval (laneKey (slot (sampled G [root 0,root 1,root 2,root 3,root 4,root 5]))) = Flag6Data.score (sampled G [root 0,root 1,root 2,root 3,root 4,root 5])
  exact (sample_six G (root 0) (root 1) (root 2) (root 3) (root 4) (root 5)) ▸ eval_matrix ..

def fastScore (g : Matrix) := laneSum laneBase laneEval 720 (fastKeys (slot g))

theorem fast_sample {n} (G : OrientedGraph n) (xs : List (Fin n)) (len : xs.length = 6) :
    fastScore (sampled G xs) = symmetricScore Flag6Data.score (sampled G xs) := by
  let root (i : Fin 6) := xs[i.val]'(by rw [len]; exact i.isLt)
  have he : (List.finRange 6).map root = xs := by
    apply List.ext_getElem <;> simp [root,len]
  unfold fastScore
  rw [fastKeys_eq]
  unfold keysOfOrders
  rw [laneSum_evalBase (by decide : 0 < laneBase)]
  · unfold symmetricScore s
    apply congrArg List.sum
    apply List.map_congr_left
    intro p _
    rw [← he, ← grid_move, move_sampled, eval_sample]
    exact (perm_moves ..).length_eq.trans (by simp)
  · intro p _
    apply laneBound
    intro i j
    exact slotBound _ _ _

end CaccettaHaggkvist.Canon6
