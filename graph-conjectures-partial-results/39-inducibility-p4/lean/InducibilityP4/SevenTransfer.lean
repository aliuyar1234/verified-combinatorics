import InducibilityP4.CanonPermutation

namespace InducibilityP4.Seven

open Flags

abbrev Labels := List (Fin 7)

structure Partition where
  roots : Labels
  left : Labels
  right : Labels
  deriving DecidableEq, BEq, Repr

private def choose : Nat → Labels → List Labels
  | 0, _ => [[]]
  | _+1, [] => []
  | k+1, x::xs => (choose k xs).map (x::·) ++ choose (k+1) xs

/-- Root sets and arms in increasing lexicographic order. The left arm contains
    the smallest non-root, so each unordered pair of arms occurs exactly once. -/
def partitions (t : Nat) : List Partition :=
  let vertices := List.finRange 7
  (choose t vertices).flatMap fun roots =>
    let rest := vertices.filter (fun i => !(roots.contains i))
    ((choose ((7-t)/2) rest).filter (fun left => left.head? == rest.head?)).map
      (fun left => ⟨roots, left, rest.filter (fun i => !(left.contains i))⟩)

def partitionSum (t : Nat) (F : Labels → Labels → Labels → Int) : Int :=
  total (partitions t) (fun p => F p.roots p.left p.right)

-- Radix sorting uses structural recursion, so the kernel can recompute every bin.
private def radix (key : α → Nat) : Nat → List α → List α
  | 0, xs => xs
  | k+1, xs =>
      let p := fun x => !(key x).testBit k
      radix key k (xs.filter p) ++ radix key k (xs.filter (fun x => !p x))

private theorem radix_perm (key : α → Nat) (k : Nat) (xs : List α) :
    (radix key k xs).Perm xs := by
  induction k generalizing xs with
  | zero => rfl
  | succ k ih => exact ((ih _).append (ih _)).trans (List.filter_append_perm _ _)

private def normalize (t : Nat) (xs : Labels) : Partition :=
  let r := (7-t)/2
  let roots := radix Fin.val 3 (xs.take t)
  let a := radix Fin.val 3 ((xs.drop t).take r)
  let b := radix Fin.val 3 (xs.drop (t+r))
  if (a.head?.map Fin.val).getD 7 ≤ (b.head?.map Fin.val).getD 7 then ⟨roots,a,b⟩ else ⟨roots,b,a⟩

def Invariant (F : Labels → Labels → Labels → Int) : Prop :=
  (∀ a b c a' b' c', a.Perm a' → b.Perm b' → c.Perm c' → F a b c = F a' b' c') ∧
  (∀ a b c, F a b c = F a c b)

private theorem normalized_value (t : Nat) (F : Labels → Labels → Labels → Int) (inv : Invariant F)
    (xs : Labels) :
    F (xs.take t) ((xs.drop t).take ((7-t)/2)) (xs.drop (t+(7-t)/2)) =
      F (normalize t xs).roots (normalize t xs).left (normalize t xs).right := by
  dsimp only [normalize]
  split
  · exact inv.1 _ _ _ _ _ _ (radix_perm _ _ _).symm
      (radix_perm _ _ _).symm (radix_perm _ _ _).symm
  · exact (inv.1 _ _ _ _ _ _ (radix_perm _ _ _).symm
      (radix_perm _ _ _).symm (radix_perm _ _ _).symm).trans (inv.2 _ _ _)

/-- Number of internal orderings of each partition, including both arm orders. -/
def multiplicity (t : Nat) := if t == 1 then 72 else if t == 3 then 48 else 240

private def byFirst (t : Nat) (x : Fin 7) :=
  (Canon.arrangements 6 ((List.finRange 7).erase x)).map (fun tail => normalize t (x :: tail))

private def rooted (t : Nat) (x : Fin 7) :=
  (partitions t).filter (fun p => p.roots.contains x)

private def copies (t : Nat) := multiplicity t / t

private def expected (t : Nat) (x : Fin 7) :=
  (rooted t x).flatMap (fun p => List.replicate (copies t) p)

private def pack (xs : Labels) : Nat :=
  xs.foldl (fun acc i => acc ||| (1 <<< i.val)) 0

private def key (p : Partition) := 128 * pack p.roots + pack p.left

private def sortedKeys (xs : List Partition) :=
  (radix Prod.fst 14 (xs.map fun p => (key p,p))).map Prod.snd

private theorem sorted_perm (xs : List Partition) : (sortedKeys xs).Perm xs := by
  simpa [sortedKeys, List.map_map, Function.comp_def] using
    (radix_perm Prod.fst 14 (xs.map fun p => (key p,p))).map Prod.snd

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem counts_1_0 : sortedKeys (byFirst 1 0) = sortedKeys (expected 1 0) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem counts_1_1 : sortedKeys (byFirst 1 1) = sortedKeys (expected 1 1) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem counts_1_2 : sortedKeys (byFirst 1 2) = sortedKeys (expected 1 2) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem counts_1_3 : sortedKeys (byFirst 1 3) = sortedKeys (expected 1 3) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem counts_1_4 : sortedKeys (byFirst 1 4) = sortedKeys (expected 1 4) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem counts_1_5 : sortedKeys (byFirst 1 5) = sortedKeys (expected 1 5) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem counts_1_6 : sortedKeys (byFirst 1 6) = sortedKeys (expected 1 6) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem counts_3_0 : sortedKeys (byFirst 3 0) = sortedKeys (expected 3 0) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem counts_3_1 : sortedKeys (byFirst 3 1) = sortedKeys (expected 3 1) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem counts_3_2 : sortedKeys (byFirst 3 2) = sortedKeys (expected 3 2) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem counts_3_3 : sortedKeys (byFirst 3 3) = sortedKeys (expected 3 3) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem counts_3_4 : sortedKeys (byFirst 3 4) = sortedKeys (expected 3 4) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem counts_3_5 : sortedKeys (byFirst 3 5) = sortedKeys (expected 3 5) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem counts_3_6 : sortedKeys (byFirst 3 6) = sortedKeys (expected 3 6) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem counts_5_0 : sortedKeys (byFirst 5 0) = sortedKeys (expected 5 0) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem counts_5_1 : sortedKeys (byFirst 5 1) = sortedKeys (expected 5 1) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem counts_5_2 : sortedKeys (byFirst 5 2) = sortedKeys (expected 5 2) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem counts_5_3 : sortedKeys (byFirst 5 3) = sortedKeys (expected 5 3) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem counts_5_4 : sortedKeys (byFirst 5 4) = sortedKeys (expected 5 4) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem counts_5_5 : sortedKeys (byFirst 5 5) = sortedKeys (expected 5 5) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem counts_5_6 : sortedKeys (byFirst 5 6) = sortedKeys (expected 5 6) := by decide +kernel

private theorem weighted_total (parts : List Partition) (k : Nat) (f : Partition → Int) :
    total (parts.flatMap (fun p => List.replicate k p)) f = (k : Int) * total parts f := by
  induction parts with
  | nil => simp [total]
  | cons a l ih =>
    change (((List.replicate k a ++ l.flatMap (fun p => List.replicate k p)).map f).sum : Int) = _
    rw [List.map_append, List.sum_append, List.map_replicate, List.sum_replicate_int]
    change (k : Int)*f a + total _ f = (k : Int)*(f a + total l f)
    rw [ih, Int.mul_add]

private theorem total_flatMap (l : List α) (f : α → List β) (g : β → Int) :
    total (l.flatMap f) g = total l (fun x => total (f x) g) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [total, List.flatMap_cons, List.map_append, List.map_cons, List.sum_append,
      List.sum_cons] at ih ⊢
    rw [ih]

private theorem total_filter (ps : List α) (p : α → Bool) (g : α → Int) :
    total (ps.filter p) g = total ps (fun x => if p x then g x else 0) := by
  induction ps with
  | nil => rfl
  | cons a l ih => cases h : p a <;> simp [total, h] at ih ⊢ <;> rw [ih]

private theorem interchange (ls : List α) (ms : List β) (g : α → β → Int) :
    total ls (fun x => total ms (g x)) = total ms (fun y => total ls (fun x => g x y)) := by
  induction ls with
  | nil => simp [total, List.map_const']
  | cons x xs ih =>
    change total ms (g x) + total xs _ = total ms (fun y => g x y + total xs (fun x => g x y))
    rw [ih, Flags.total_add]

private theorem total_congr_mem (l : List α) (f g : α → Int) (h : ∀ x ∈ l, f x = g x) :
    total l f = total l g := congrArg List.sum (List.map_congr_left h)

private theorem card_totals (t : Nat) (ht : t = 1 ∨ t = 3 ∨ t = 5) (f : Partition → Int) :
    total (List.finRange 7) (fun x => total (expected t x) f) =
      (multiplicity t : Int) * total (partitions t) f := by
  have hm : copies t * t = multiplicity t := by rcases ht with rfl | rfl | rfl <;> decide
  have hlen : (partitions t).all (fun p =>
      (List.finRange 7).countP (fun x => p.roots.contains x) == t) = true := by
    rcases ht with rfl | rfl | rfl <;> decide +kernel
  have hsum (p : Partition) (hp : p ∈ partitions t) :
      total (List.finRange 7) (fun x => if p.roots.contains x then f p else 0) = (t : Int) * f p := by
    have hc : (List.finRange 7).countP (fun x => p.roots.contains x) = t :=
      eq_of_beq (List.all_eq_true.mp hlen p hp)
    rw [← total_filter, total_const, ← List.countP_eq_length_filter, hc]
  simp only [expected, weighted_total, rooted, total_filter, Flags.total_mul]
  rw [interchange]
  have hi : total (partitions t) (fun p => total (List.finRange 7)
      (fun x => if p.roots.contains x then f p else 0)) =
      total (partitions t) (fun p => (t : Int)*f p) :=
    total_congr_mem _ _ _ hsum
  rw [hi, Flags.total_mul, ← Int.mul_assoc, ← Int.natCast_mul, hm]

/-- On seven distinct labels, forgetting order within each block and exchanging arms
    divides the full flag sum by 72, 48, and 240 at root sizes 1, 3, and 5. -/
theorem symmetrize_eq_partitionSum (t : Nat) (ht : t = 1 ∨ t = 3 ∨ t = 5)
    (F : Labels → Labels → Labels → Int) (inv : Invariant F) :
    symmetrize (Canon.orders 7) (fun xs => F (xs.take t) ((xs.drop t).take ((7-t)/2))
      (xs.drop (t+(7-t)/2))) (List.finRange 7) =
      (multiplicity t : Int) * partitionSum t F := by
  let f (p : Partition) := F p.roots p.left p.right
  have he (x : Fin 7) : sortedKeys (byFirst t x) = sortedKeys (expected t x) := by
    rcases ht with rfl | rfl | rfl
    · exact (show ∀ x : Fin 7, sortedKeys (byFirst 1 x) = sortedKeys (expected 1 x) from by
        simp only [Fin.forall_fin_succ]
        exact ⟨counts_1_0, counts_1_1, counts_1_2, counts_1_3, counts_1_4, counts_1_5, counts_1_6, fun j => j.elim0⟩) x
    · exact (show ∀ x : Fin 7, sortedKeys (byFirst 3 x) = sortedKeys (expected 3 x) from by
        simp only [Fin.forall_fin_succ]
        exact ⟨counts_3_0, counts_3_1, counts_3_2, counts_3_3, counts_3_4, counts_3_5, counts_3_6, fun j => j.elim0⟩) x
    · exact (show ∀ x : Fin 7, sortedKeys (byFirst 5 x) = sortedKeys (expected 5 x) from by
        simp only [Fin.forall_fin_succ]
        exact ⟨counts_5_0, counts_5_1, counts_5_2, counts_5_3, counts_5_4, counts_5_5, counts_5_6, fun j => j.elim0⟩) x
  have h (x : Fin 7) : (byFirst t x).Perm (expected t x) := by
    apply (sorted_perm _).symm.trans
    rw [he]
    exact sorted_perm _
  rw [Canon.symmetrize_eq_arrangements 7 _ (List.length_finRange) (List.nodup_finRange 7)]
  change total ((List.finRange 7).flatMap _) _ = _
  rw [total_flatMap]
  calc
    _ = total (List.finRange 7) (fun x => total (byFirst t x) f) := by
      apply total_congr_mem
      intro x _
      simp only [byFirst, total, List.map_map, Function.comp_def, f, normalized_value t F inv]
    _ = total (List.finRange 7) (fun x => total (expected t x) f) :=
      total_congr_mem _ _ _ (fun x _ => Canon.total_perm (h x) f)
    _ = _ := card_totals t ht f

/-- Invariance is only needed for the target root and arm sizes. -/
def InvariantAt (t : Nat) (F : Labels → Labels → Labels → Int) : Prop :=
  (∀ a b c a' b' c', a.length = t → b.length = (7-t)/2 → c.length = (7-t)/2 →
    a.Perm a' → b.Perm b' → c.Perm c' → F a b c = F a' b' c') ∧
  (∀ a b c, a.length = t → b.length = (7-t)/2 → c.length = (7-t)/2 → F a b c = F a c b)

private def hasShape (t : Nat) (a b c : Labels) :=
  a.length == t && b.length == (7-t)/2 && c.length == (7-t)/2

private theorem shape_iff (t : Nat) (a b c : Labels) :
    hasShape t a b c = true ↔ a.length = t ∧ b.length = (7-t)/2 ∧ c.length = (7-t)/2 := by
  simp [hasShape, and_assoc]

private theorem guarded_invariant (t : Nat) (F : Labels → Labels → Labels → Int)
    (h : InvariantAt t F) :
    Invariant (fun a b c => if hasShape t a b c then F a b c else 0) := by
  constructor
  · intro a b c a' b' c' pa pb pc
    have he : hasShape t a b c = hasShape t a' b' c' := by
      simp [hasShape, pa.length_eq, pb.length_eq, pc.length_eq]
    by_cases hh : hasShape t a b c = true
    · obtain ⟨ha,hb,hc⟩ := (shape_iff _ _ _ _).mp hh
      simp [← he, hh, h.1 _ _ _ _ _ _ ha hb hc pa pb pc]
    · simp [← he, hh]
  · intro a b c
    have he : hasShape t a b c = hasShape t a c b := by
      simp only [hasShape, Bool.and_assoc, Bool.and_comm (b.length == _) (c.length == _)]
    by_cases hh : hasShape t a b c = true
    · obtain ⟨ha,hb,hc⟩ := (shape_iff _ _ _ _).mp hh
      simp [← he, hh, h.2 _ _ _ ha hb hc]
    · simp [← he, hh]

private theorem length_arr (k : Nat) (l ys : Labels) (hy : ys ∈ Canon.arrangements k l) :
    ys.length = k := by
  induction k generalizing l ys with
  | zero => simp [Canon.arrangements] at hy; simp [hy]
  | succ k ih =>
    obtain ⟨a,_,hy⟩ := List.mem_flatMap.mp hy
    obtain ⟨tail,ht,rfl⟩ := List.mem_map.mp hy
    simp [ih _ _ ht]

theorem symmetrize_eq_partitionSum_of_sizes (t : Nat) (ht : t = 1 ∨ t = 3 ∨ t = 5)
    (F : Labels → Labels → Labels → Int) (inv : InvariantAt t F) :
    symmetrize (Canon.orders 7) (fun xs => F (xs.take t) ((xs.drop t).take ((7-t)/2))
      (xs.drop (t+(7-t)/2))) (List.finRange 7) =
      (multiplicity t : Int) * partitionSum t F := by
  let f a b c := if hasShape t a b c then F a b c else 0
  have h := symmetrize_eq_partitionSum t ht f (guarded_invariant t F inv)
  rw [Canon.symmetrize_eq_arrangements 7 _ (List.length_finRange) (List.nodup_finRange 7)] at h ⊢
  have hparts : (partitions t).all (fun p => hasShape t p.roots p.left p.right) = true := by
    rcases ht with rfl | rfl | rfl <;> decide +kernel
  calc
    _ = total (Canon.arrangements 7 (List.finRange 7)) (fun xs =>
       f (xs.take t) ((xs.drop t).take ((7-t)/2)) (xs.drop (t+(7-t)/2))) := by
      apply total_congr_mem
      intro xs hx
      have hlen := length_arr 7 _ xs hx
      have hs : hasShape t (xs.take t) ((xs.drop t).take ((7-t)/2)) (xs.drop (t+(7-t)/2)) = true := by
        apply (shape_iff _ _ _ _).mpr
        rcases ht with rfl | rfl | rfl <;> simp [hlen]
      simp [f, hs]
    _ = _ := h
    _ = _ := by
      apply congrArg (_ * ·)
      apply total_congr_mem
      intro part hp
      simp [f, List.all_eq_true.mp hparts part hp]

end InducibilityP4.Seven
