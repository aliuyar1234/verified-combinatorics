import InducibilityP4.Flags
import InducibilityP4.Extremal

namespace InducibilityP4.Diffuse

open Flags

/-- Number of unordered pairs of sample positions with matching labels. -/
def collisions [BEq α] : List α → Nat
  | [] => 0
  | x :: xs => xs.count x + collisions xs

private theorem collisions_zero [BEq α] [LawfulBEq α] (xs : List α) :
    collisions xs = 0 ↔ xs.Nodup := by
  induction xs with
  | nil => simp [collisions]
  | cons x xs ih => simp [collisions, Nat.add_eq_zero_iff, ih, List.count_eq_zero]

/-- Number of pairs of distinct positions in a sample of length `k`. -/
def pairs : Nat → Nat
  | 0 => 0
  | k+1 => k + pairs k

private theorem indicator_sum {n : Nat} (x : Fin n) :
    total (List.finRange n) (fun y => if x = y then 1 else 0) = 1 := by
  have hi (ys : List (Fin n)) :
      total ys (fun y => if x = y then 1 else 0) = (ys.count x : Int) := by
    induction ys with
    | nil => rfl
    | cons y ys ih =>
      change (if x = y then 1 else 0) + total ys _ = _
      rw [ih]
      by_cases h : x = y
      · subst y; simp [Int.add_comm]
      · simp [h, Ne.symm h]
  rw [hi]
  have hh := List.nodup_iff_count_eq_ite.mp (List.nodup_finRange n) x
  simp_all

private theorem total_counts {n : Nat} (xs : List (Fin n)) :
    total (List.finRange n) (fun y => (xs.count y : Int)) = xs.length := by
  induction xs with
  | nil => simp [total_const]
  | cons x xs ih =>
    have h (y : Fin n) : ((x::xs).count y : Int) =
        (if x = y then 1 else 0) + (xs.count y : Int) := by
      by_cases he : x = y <;> simp [he, Int.add_comm]
    simp only [h, total_add, indicator_sum, ih, List.length_cons, Int.natCast_add, Int.natCast_one]
    omega

/-- For uniform sampling, each pair of positions collides with probability exactly `1/n`.
    This identity is cross-multiplied and also holds when the vertex set is empty. -/
theorem collision_mass (n k : Nat) :
    (n : Int) * sample (List.finRange n) k (fun xs => (collisions xs : Int)) =
      (pairs k : Int) * (n : Int)^k := by
  let V := List.finRange n
  induction k with
  | zero => simp [pairs, sample, collisions]
  | succ k ih =>
    have counts : (total V fun y => sample V k (fun xs => (xs.count y : Int))) =
        (n : Int)^k * k := by
      rw [← sample_rows]
      have h := sample_congr V k (fun xs => total V (fun y => (xs.count y : Int)))
        (fun _ => (k : Int)) (fun xs hx => by rw [total_counts, hx])
      simpa only [sample_const, V, List.length_finRange] using h
    change (n : Int) * (total V fun y => sample V k (fun xs => ((xs.count y + collisions xs : Nat) : Int))) = _
    simp only [Int.natCast_add, sample_add, total_add, total_const, counts, V, List.length_finRange]
    rw [Int.mul_add, ih]
    simp only [pairs, Int.natCast_add, Int.add_mul, Int.pow_succ]
    ac_rfl

/-- If two integer tests agree at all collision-free samples, and their pointwise
    difference is at most `B`, their normalized averages differ by at most `B * pairs k / n`. -/
theorem transfer {n k : Nat} (B : Nat) (f g : List (Fin n) → Int)
    (same : ∀ xs, xs.length = k → xs.Nodup → f xs = g xs)
    (bounded : ∀ xs, xs.length = k → f xs ≤ g xs + B) :
    (n : Int) * sample (List.finRange n) k f ≤
    (n : Int) * sample (List.finRange n) k g + (B : Int) * pairs k * (n : Int)^k := by
  let V := List.finRange n
  have point (xs : List (Fin n)) (hx : xs.length = k) :
      f xs ≤ g xs + (B : Int) * collisions xs := by
    by_cases h : xs.Nodup
    · rw [same xs hx h, (collisions_zero xs).mpr h]; simp
    · have hc : 1 ≤ (collisions xs : Int) := by
        have hn := mt (collisions_zero xs).mp h
        omega
      have hb := Int.mul_le_mul_of_nonneg_left hc (Int.natCast_nonneg B)
      have := bounded xs hx
      omega
  have h := sample_mono V k f _ point
  rw [sample_add, sample_mul] at h
  have hh := Int.mul_le_mul_of_nonneg_left h (Int.natCast_nonneg n)
  rw [Int.mul_add, Int.mul_left_comm (n : Int) (B : Int), collision_mass] at hh
  simpa only [Int.mul_assoc] using hh

end InducibilityP4.Diffuse

namespace InducibilityP4.Diffuse

open Flags FinGraph

/-- Toggle the adjacency of two distinct vertices. Equal endpoints give the identity edit. -/
def edgeEdit {n} (G : FinGraph n) (s t : Fin n) : FinGraph n where
  adj x y := if s ≠ t ∧ ((x = s ∧ y = t) ∨ (x = t ∧ y = s)) then !G.adj x y else G.adj x y
  irrefl x := by simp [G.irrefl]; grind
  symm x y := by rw [G.symm]; grind

/-- Toggle the adjacencies incident to one vertex. -/
def starEdit {n} (G : FinGraph n) (s : Fin n) : FinGraph n where
  adj x y := if (x == s) != (y == s) then !G.adj x y else G.adj x y
  irrefl x := by simp [G.irrefl]
  symm x y := by rw [G.symm]; cases x == s <;> cases y == s <;> rfl

theorem edge_pullback {n k} (G : FinGraph n) (f : Fin k → Fin n)
    (inj : ∀ a b, f a = f b → a = b) (s t : Fin k) :
    edgeEdit (G.pullback f) s t = (edgeEdit G (f s) (f t)).pullback f := by
  have iff (a b) : (f a = f b) ↔ a = b := ⟨inj a b, congrArg f⟩
  have ne : f s ≠ f t ↔ s ≠ t := not_congr (iff s t)
  simp only [edgeEdit, pullback, iff, ne]

theorem star_pullback {n k} (G : FinGraph n) (f : Fin k → Fin n)
    (inj : ∀ a b, f a = f b → a = b) (s : Fin k) :
    starEdit (G.pullback f) s = (starEdit G (f s)).pullback f := by
  have eq (a b) : (f a == f b) = (a == b) := by
    apply Bool.eq_iff_iff.mpr
    simpa using (show f a = f b ↔ a = b from ⟨inj a b, congrArg f⟩)
  simp only [starEdit, pullback, eq]

/-- Difference in directed path indicators when the base graph is edited. -/
def editDelta {n} (G H : FinGraph n) (xs : List (Fin n)) :=
  directedPath G xs - directedPath H xs

private theorem path_count {n} (G : FinGraph n) :
    sample (List.finRange n) 4 (directedPath G) = (G.p4DirectedCount : Int) := by
  simpa using sample_path G 0

/-- Root weights may be arbitrary nonnegative integers. This includes a squared
    conditional flag total at a root or root pair. -/
theorem base_edit_nonneg {n} {G : FinGraph n}
    (opt : G.IsWeightedMaximizer (fun _ => 1)) (roots : List β)
    (edit : β → FinGraph n) (w : β → Nat) :
    0 ≤ sample (List.finRange n) 4 (fun xs => total roots fun r =>
      (w r : Int) * editDelta G (edit r) xs) := by
  have h (r : β) : 0 ≤ sample (List.finRange n) 4 (editDelta G (edit r)) := by
    have hc := opt (edit r) (fun _ => 1) rfl
    simp only [weightedDirectedCount_const, Nat.one_pow, Nat.one_mul] at hc
    have he (xs : List (Fin n)) : editDelta G (edit r) xs =
        directedPath G xs + (-1)*directedPath (edit r) xs := by unfold editDelta; omega
    rw [show editDelta G (edit r) = _ from funext he, sample_add, sample_mul, path_count, path_count]
    omega
  rw [sample_rows]
  simp only [sample_mul]
  have hh := total_mono roots (fun _ => 0) _ (fun r _ => Int.mul_nonneg (Int.natCast_nonneg (w r)) (h r))
  simpa [total_const] using hh

private theorem agree_path {n} (G H : FinGraph n) (xs : List (Fin n))
    (h : ∀ x ∈ xs, ∀ y ∈ xs, G.adj x y = H.adj x y) :
    directedPath G xs = directedPath H xs := by
  match xs with
  | a::b::c::d::tl =>
    have eq : G.isPath4 a b c d = H.isPath4 a b c d := by
      simp only [isPath4, h a (by simp) b (by simp), h b (by simp) c (by simp),
        h c (by simp) d (by simp), h a (by simp) c (by simp), h a (by simp) d (by simp),
        h b (by simp) d (by simp)]
    exact congrArg (fun z : Bool => if z then (1 : Int) else 0) eq
  | [] | [_] | [_,_] | [_,_,_] => rfl

private theorem outside_star {n} (G : FinGraph n) (r : Fin n) (xs : List (Fin n)) (hr : r ∉ xs) :
    editDelta G (starEdit G r) xs = 0 := by
  apply Int.sub_eq_zero.mpr
  apply agree_path
  intro x hx y hy
  have hxr : x ≠ r := fun e => hr (e ▸ hx)
  have hyr : y ≠ r := fun e => hr (e ▸ hy)
  have ex : (x == r) = false := by apply Bool.eq_false_iff.mpr; simpa using hxr
  have ey : (y == r) = false := by apply Bool.eq_false_iff.mpr; simpa using hyr
  simp [starEdit, ex, ey]

private theorem outside_edge {n} (G : FinGraph n) (r t : Fin n) (xs : List (Fin n))
    (hr : r ∉ xs ∨ t ∉ xs) : editDelta G (edgeEdit G r t) xs = 0 := by
  apply Int.sub_eq_zero.mpr
  apply agree_path
  intro x hx y hy
  simp only [edgeEdit]
  split <;> grind

private theorem total_at {n} (x : Fin n) (c : Int) :
    total (List.finRange n) (fun y => if x = y then c else 0) = c := by
  have eq (y : Fin n) : (if x = y then c else 0) = c * (if x = y then 1 else 0) := by
    split <;> simp
  simp only [eq, total_mul, indicator_sum, Int.mul_one]

private theorem total_supported {n} (xs : List (Fin n)) (hxs : xs.Nodup) (F : Fin n → Int)
    (hs : ∀ x, x ∉ xs → F x = 0) : total xs F = total (List.finRange n) F := by
  induction xs generalizing F with
  | nil =>
    have h : F = fun _ => 0 := funext (fun x => hs x (by simp))
    simp [h, total_const]
  | cons x xs ih =>
    obtain ⟨hx,ht⟩ := List.nodup_cons.mp hxs
    let R := fun y => if x = y then 0 else F y
    have hres := ih ht R (by
      intro y hy
      by_cases e : x = y
      · simp [R,e]
      · simp [R,e,hs y (by simp [hy,Ne.symm e])])
    have he : ∀ y, F y = (if x = y then F x else 0) + R y := by
      intro y; by_cases e : x = y
      · subst y; simp [R]
      · simp [R,e]
    have hxsEq : total xs F = total xs R := by
      unfold total
      congr 1
      apply List.map_congr_left
      intro y hy
      have hne : x ≠ y := fun e => hx (e ▸ hy)
      simp [R,hne]
    change F x + total xs F = _
    rw [hxsEq,hres]
    conv => rhs; rw [show F = (fun y => (if x = y then F x else 0) + R y) from funext he, total_add, total_at]

end InducibilityP4.Diffuse

namespace InducibilityP4.Diffuse

open Flags FinGraph

private theorem repeat_delta {n} (G H : FinGraph n) (xs : List (Fin n)) (hl : xs.length = 4)
    (rep : ¬ xs.Nodup) : editDelta G H xs = 0 := by
  have hzero (J : FinGraph n) : directedPath J xs = 0 := by
    match xs with
    | [a,b,c,d] =>
      change (if J.isPath4 a b c d then (1 : Int) else 0) = 0
      split
      · rename_i path
        simp only [isPath4, Bool.and_eq_true, bne_iff_ne] at path
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil,
          List.nodup_nil] at rep
        grind [Fin.ext_iff]
      · rfl
    | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_::_ => simp [List.length_cons] at hl
  simp only [editDelta, hzero, Int.sub_self]

/-- Root the edit at each position of an ordered path test. -/
def starRow {n} (G : FinGraph n) (A : Fin n → Nat) (xs : List (Fin n)) :=
  total xs fun r => (A r : Int) * editDelta G (starEdit G r) xs

/-- Ordered root pairs. An edit with equal endpoints contributes zero. -/
def edgeRow {n} (G : FinGraph n) (A : Fin n → Fin n → Nat) (xs : List (Fin n)) :=
  total xs fun r => total xs fun t => (A r t : Int) * editDelta G (edgeEdit G r t) xs

theorem starRow_nonneg {n} {G : FinGraph n} (opt : G.IsWeightedMaximizer (fun _ => 1)) (A) :
    0 ≤ sample (List.finRange n) 4 (starRow G A) := by
  let V := List.finRange n
  have eq (xs : List (Fin n)) (hl : xs.length = 4) : starRow G A xs =
      total V (fun r => (A r : Int) * editDelta G (starEdit G r) xs) := by
    by_cases h : xs.Nodup
    · exact total_supported xs h _ (fun r hr => by simp [outside_star G r xs hr])
    · simp only [starRow, repeat_delta _ _ xs hl h, Int.mul_zero, total_const]
  rw [sample_congr V 4 _ _ eq]
  exact base_edit_nonneg opt V (starEdit G) A

theorem edgeRow_nonneg {n} {G : FinGraph n} (opt : G.IsWeightedMaximizer (fun _ => 1)) (A) :
    0 ≤ sample (List.finRange n) 4 (edgeRow G A) := by
  let V := List.finRange n
  have eq (xs : List (Fin n)) (hl : xs.length = 4) : edgeRow G A xs =
      total V (fun r => total V (fun t => (A r t : Int) * editDelta G (edgeEdit G r t) xs)) := by
    by_cases h : xs.Nodup
    · have inner (r) : total xs (fun t => (A r t : Int) * editDelta G (edgeEdit G r t) xs) =
          total V (fun t => (A r t : Int) * editDelta G (edgeEdit G r t) xs) :=
        total_supported xs h _ (fun t ht => by simp [outside_edge G r t xs (Or.inr ht)])
      simp only [edgeRow, inner]
      apply total_supported xs h
      intro r hr
      simp only [outside_edge G r _ xs (Or.inl hr), Int.mul_zero, total_const, Int.mul_zero]
    · simp only [edgeRow, repeat_delta _ _ xs hl h, Int.mul_zero, total_const]
  rw [sample_congr V 4 _ _ eq, sample_rows]
  have hh := total_mono V (fun _ => 0) _ (fun r _ => base_edit_nonneg opt V (edgeEdit G r) (A r))
  simpa [total_const] using hh

end InducibilityP4.Diffuse

namespace InducibilityP4.Diffuse

open Flags FinGraph

private def labels (xs : List α) (i : Fin xs.length) := xs[i.val]

private theorem recover (xs : List α) : (List.finRange xs.length).map (labels xs) = xs := by
  simpa only [List.finRange, List.map_ofFn, Function.comp_def, labels] using
    (List.ofFn_getElem (xs := xs))

private theorem labels_inj (xs : List α) (h : xs.Nodup) :
    ∀ i j, labels xs i = labels xs j → i = j :=
  fun _ _ he => Fin.ext (h.getElem_inj.mp he)

def sampledStarRow {n} (G : FinGraph n) (A : Fin n → Nat) (xs : List (Fin n)) :=
  starRow (G.pullback (labels xs)) (fun i => A (labels xs i)) (List.finRange xs.length)

def sampledEdgeRow {n} (G : FinGraph n) (A : Fin n → Fin n → Nat) (xs : List (Fin n)) :=
  edgeRow (G.pullback (labels xs)) (fun i j => A (labels xs i) (labels xs j)) (List.finRange xs.length)

private theorem total_map (xs : List α) (f : α → β) (w : β → Int) :
    total (xs.map f) w = total xs (fun i => w (f i)) := by simp [total,List.map_map,Function.comp_def]

private theorem lift_star {k n} (G : FinGraph n) (A : Fin n → Nat) (f : Fin k → Fin n)
    (inj : ∀ a b, f a = f b → a = b) (l : List (Fin k)) :
    starRow G A (l.map f) = starRow (G.pullback f) (fun i => A (f i)) l := by
  simp only [starRow, total_map, editDelta, directed_map, star_pullback G f inj]

private theorem lift_edge {k n} (G : FinGraph n) (A : Fin n → Fin n → Nat) (f : Fin k → Fin n)
    (inj : ∀ a b, f a = f b → a = b) (l : List (Fin k)) :
    edgeRow G A (l.map f) = edgeRow (G.pullback f) (fun i j => A (f i) (f j)) l := by
  simp only [edgeRow, total_map, editDelta, directed_map, edge_pullback G f inj]

private theorem path_range {n} (G : FinGraph n) (xs : List (Fin n)) :
    0 ≤ directedPath G xs ∧ directedPath G xs ≤ 1 := by
  match xs with
  | a::b::c::d::_ => cases hp : G.isPath4 a b c d <;> simp [directedPath,hp]
  | [] | [_] | [_,_] | [_,_,_] => simp [directedPath]

private theorem term_lower {n} (G H : FinGraph n) (xs : List (Fin n)) (a B : Nat) (hb : a ≤ B) :
    -(B : Int) ≤ a * editDelta G H xs := by
  have h1 := path_range G xs
  have h2 := path_range H xs
  have hd : -1 ≤ editDelta G H xs := by unfold editDelta; omega
  have := Int.mul_le_mul_of_nonneg_left hd (Int.natCast_nonneg a)
  omega

private theorem star_lower {n} (G : FinGraph n) (A : Fin n → Nat) (xs : List (Fin n)) (B : Nat)
    (hb : ∀ i, A i ≤ B) : (xs.length : Int) * (-(B : Int)) ≤ starRow G A xs := by
  simpa only [total_const,starRow] using total_mono xs (fun _ => -(B:Int)) _
    (fun r _ => term_lower G (starEdit G r) xs _ B (hb r))

private theorem edge_lower {n} (G : FinGraph n) (A : Fin n → Fin n → Nat) (xs : List (Fin n))
    (B : Nat) (hb : ∀ i j, A i j ≤ B) :
    (xs.length : Int) * ((xs.length : Int)* (-(B : Int))) ≤ edgeRow G A xs := by
  have h (r) := total_mono xs (fun _ => -(B:Int)) _
    (fun t _ => term_lower G (edgeEdit G r t) xs _ B (hb r t))
  simp only [total_const] at h
  simpa only [total_const,edgeRow] using total_mono xs _ _ (fun r _ => h r)

/-- A nonnegative weight at each vertex can multiply the sampled-star edit.
    The unnormalized error is at most `24 B n³` on uniform maximizers. -/
theorem sampledStar_bound {n : Nat} {G : FinGraph n} (opt : G.IsWeightedMaximizer (fun _ => 1))
    (A : Fin n → Nat) (B : Nat) (hb : ∀ r, A r ≤ B) :
    0 ≤ (n : Int) * sample (List.finRange n) 4 (sampledStarRow G A) + 24*B*(n : Int)^4 := by
  have same (xs : List (Fin n)) (h : xs.Nodup) : starRow G A xs = sampledStarRow G A xs := by
    simpa only [recover, sampledStarRow] using lift_star G A (labels xs) (labels_inj xs h) (List.finRange _)
  have h := transfer (k:=4) (4*B) (starRow G A) (sampledStarRow G A) (fun xs _ => same xs) (by
    intro xs hl
    by_cases dup : xs.Nodup
    · rw [same xs dup]; omega
    · have hz : starRow G A xs = 0 := by simp [starRow,repeat_delta _ _ xs hl dup,total_const]
      have hh := star_lower (G.pullback (labels xs)) _ (List.finRange xs.length) B (fun i => hb (labels xs i))
      simp only [List.length_finRange,hl] at hh
      change _ ≤ sampledStarRow G A xs at hh
      rw [hz]; omega)
  have hn := Int.mul_nonneg (Int.natCast_nonneg n) (starRow_nonneg opt A)
  have he : ((4*B : Nat) : Int)*(pairs 4 : Nat) = 24*B := by change _ * 6 = _; omega
  rw [he] at h
  omega

/-- A nonnegative weight at each ordered root pair can multiply the sampled-edge edit.
    The unnormalized error is at most `96 B n³` on uniform maximizers. -/
theorem sampledEdge_bound {n : Nat} {G : FinGraph n} (opt : G.IsWeightedMaximizer (fun _ => 1))
    (A : Fin n → Fin n → Nat) (B : Nat) (hb : ∀ r t, A r t ≤ B) :
    0 ≤ (n : Int) * sample (List.finRange n) 4 (sampledEdgeRow G A) + 96*B*(n : Int)^4 := by
  have same (xs : List (Fin n)) (h : xs.Nodup) : edgeRow G A xs = sampledEdgeRow G A xs := by
    simpa only [recover, sampledEdgeRow] using lift_edge G A (labels xs) (labels_inj xs h) (List.finRange _)
  have h := transfer (k:=4) (16*B) (edgeRow G A) (sampledEdgeRow G A) (fun xs _ => same xs) (by
    intro xs hl
    by_cases dup : xs.Nodup
    · rw [same xs dup]; omega
    · have hz : edgeRow G A xs = 0 := by simp [edgeRow,repeat_delta _ _ xs hl dup,total_const]
      have hh := edge_lower (G.pullback (labels xs)) _ (List.finRange xs.length) B (fun i j => hb (labels xs i) (labels xs j))
      simp only [List.length_finRange,hl] at hh
      change _ ≤ sampledEdgeRow G A xs at hh
      rw [hz]; omega)
  have hn := Int.mul_nonneg (Int.natCast_nonneg n) (edgeRow_nonneg opt A)
  have he : ((16*B : Nat) : Int)*(pairs 4 : Nat) = 96*B := by change _ * 6 = _; omega
  rw [he] at h
  omega

end InducibilityP4.Diffuse

namespace InducibilityP4.Diffuse

open FinGraph

/-- A cubic-error estimate only needs to hold on one uniform maximizing graph per order.
    Balanced blowups then remove the error for every graph, including at small orders. -/
theorem allOrders_of_uniform_maximizers {p q C N : Nat} (hq : 0 < q)
    (cert : ∀ n, N ≤ n → ∃ G : FinGraph n,
      G.IsWeightedMaximizer (fun _ => 1) ∧ q*(12*G.p4DirectedCount) ≤ p*n^4 + C*n^3) :
    Target_InducibilityP4_AllOrders p q := by
  apply allOrders_of_cubic_error (C := C) (N := N) hq
  intro n hn H
  obtain ⟨G,opt,bound⟩ := cert n hn
  have h := opt H (fun _ => 1) rfl
  simp only [weightedDirectedCount_const, Nat.one_pow, Nat.one_mul] at h
  exact Nat.le_trans (Nat.mul_le_mul_left q (Nat.mul_le_mul_left 12 h)) bound

end InducibilityP4.Diffuse
