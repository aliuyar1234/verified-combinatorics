import CaccettaHaggkvist.FlagGraphs

namespace CaccettaHaggkvist.Canon6
open FlagCertificate

abbrev Matrix := List (List E)

def sampled {n} (G : OrientedGraph n) (xs : List (Fin n)) : Matrix :=
  xs.map fun x => xs.map (rel G x)

def extend (g : Matrix) (edges : List E) : Matrix :=
  (.z :: edges.map E.rev) :: List.zipWith List.cons edges g

theorem sampled_cons {n} (G : OrientedGraph n) (x : Fin n) (xs : List (Fin n)) :
    sampled G (x :: xs) = extend (sampled G xs) (xs.map (fun y => rel G y x)) := by
  have loop : rel G x x = .z := by simp [rel, G.loopless]
  simp only [sampled, extend, List.map_cons, loop, List.map_map, Function.comp_def, rel_rev,
    List.zipWith_map]
  congr 1
  induction xs with
  | nil => rfl
  | cons a xs ih => simp_all

def trit : E → Nat | .z => 0 | .f => 1 | .b => 2
def pack : List E → Nat
  | [] => 0
  | x::xs => trit x + 3 * pack xs
def unpack : Nat → Nat → List E
  | 0, _ => []
  | k+1, v => (match v%3 with | 0 => E.z | 1 => E.f | _ => E.b) :: unpack k (v/3)

theorem pack_lt (xs : List E) : pack xs < 3^xs.length := by
  induction xs with
  | nil => decide
  | cons x xs ih => cases x <;> simp only [pack, trit, List.length_cons, Nat.pow_succ] <;> omega

theorem unpack_pack (xs : List E) : unpack xs.length (pack xs) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> simp [pack, trit, unpack, Nat.add_mul_div_left, ih]

def swapAt {α : Type} : Nat → List α → List α
  | 0, x :: y :: rest => y :: x :: rest
  | i+1, x :: rest => x :: swapAt i rest
  | _, xs => xs

theorem map_swapAt (f : α → β) (i : Nat) (xs : List α) :
    (swapAt i xs).map f = swapAt i (xs.map f) := by
  induction i generalizing xs with
  | zero => cases xs with
    | nil => rfl
    | cons a l => cases l <;> rfl
  | succ i ih => cases xs <;> simp [swapAt, ih]

theorem perm_swapAt (i : Nat) (xs : List α) : (swapAt i xs).Perm xs := by
  induction i generalizing xs with
  | zero => cases xs with
    | nil => rfl
    | cons x xs => cases xs with
      | nil => rfl
      | cons y xs => exact List.Perm.swap x y xs
  | succ i ih => cases xs with
    | nil => rfl
    | cons x xs => exact (ih xs).cons x

def swapMatrix (i : Nat) (g : Matrix) := (swapAt i g).map (swapAt i)

theorem swap_sampled {n} (G : OrientedGraph n) (i) (xs : List (Fin n)) :
    swapMatrix i (sampled G xs) = sampled G (swapAt i xs) := by
  simp only [swapMatrix, sampled, ← map_swapAt, List.map_map, Function.comp_def]

def moves (word : List Nat) (xs : List α) := word.foldl (fun v i => swapAt i v) xs
def moveMatrix (word : List Nat) (g : Matrix) := word.foldl (fun m i => swapMatrix i m) g

theorem move_sampled {n} (G : OrientedGraph n) (w) (xs : List (Fin n)) :
    moveMatrix w (sampled G xs) = sampled G (moves w xs) := by
  induction w generalizing xs with
  | nil => rfl
  | cons i w ih => exact (congrArg (moveMatrix w) (swap_sampled G i xs)).trans (ih _)

theorem perm_moves (w : List Nat) (xs : List α) : (moves w xs).Perm xs := by
  induction w generalizing xs with
  | nil => rfl
  | cons i w ih => exact (ih _).trans (perm_swapAt i xs)

def cell (g : Matrix) (i j : Nat) := ((g[i]?).getD [])[j]?.getD .z

def triangle (g : Matrix) (i j k : Nat) : Bool :=
  cell g i j == .f && cell g j k == .f && cell g k i == .f

private theorem cell_arc {n} (G : OrientedGraph n) (xs : List (Fin n)) {i j}
    (h : cell (sampled G xs) i j = .f) :
    ∃ (hi : i < xs.length) (hj : j < xs.length), G.arc xs[i] xs[j] = true := by
  by_cases hi : i < xs.length
  · by_cases hj : j < xs.length
    · refine ⟨hi, hj, (rel_f G _ _).mp ?_⟩
      simpa [cell, sampled, List.getElem?_eq_getElem, hi, hj] using h
    · simp [cell, sampled, List.getElem?_eq_getElem, hi, List.getElem?_eq_none, hj] at h
  · simp [cell, sampled, List.getElem?_eq_none, hi] at h

theorem triangle_sampled {n} (G : OrientedGraph n) (free : ¬G.HasDirectedTriangle)
    (xs : List (Fin n)) (i j k : Nat) : triangle (sampled G xs) i j k = false := by
  cases h : triangle (sampled G xs) i j k with
  | false => rfl
  | true =>
    simp only [triangle, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨hi,hj,ha⟩ := cell_arc G xs h.1.1
    obtain ⟨_,hk,hb⟩ := cell_arc G xs h.1.2
    obtain ⟨_,_,hc⟩ := cell_arc G xs h.2
    exact False.elim (free ⟨_,_,_,ha,hb,hc⟩)

theorem moves_cons (x : α) (xs : List α) (w : List Nat) :
    moves (w.map Nat.succ) (x :: xs) = x :: moves w xs := by
  induction w generalizing xs with
  | nil => rfl
  | cons i w ih => exact ih (swapAt i xs)

structure Tables where
  count : Nat → Nat
  rep : Nat → Nat → Matrix
  entry : Nat → Nat → Nat → Nat
  word : Nat → Nat → List Nat

/-- A small entry identifies a forbidden triangle. Otherwise the entry encodes
the next representative and the permutation witnessing that identification. -/
def step (t : Tables) (k i e : Nat) : Bool :=
  let g := extend (t.rep k i) (unpack k e)
  let v := t.entry k i e
  if v < 216 then triangle g (v / 36) (v / 6 % 6) (v % 6)
  else
    let key := v - 216
    decide (key / 720 < t.count (k+1)) &&
      decide (moveMatrix (t.word (k+1) (key%720)) g = t.rep (k+1) (key/720))

theorem canonical_sample {n} (G : OrientedGraph n) (free : ¬G.HasDirectedTriangle)
    (t : Tables) (empty : t.rep 0 0 = []) (base : 0 < t.count 0)
    (steps : ∀ k < 6, ∀ i < t.count k, ∀ e < 3^k, step t k i e = true)
    (xs : List (Fin n)) (len : xs.length ≤ 6) :
    ∃ word i, i < t.count xs.length ∧ sampled G (moves word xs) = t.rep xs.length i := by
  induction xs with
  | nil => exact ⟨[], 0, base, empty.symm⟩
  | cons x xs ih =>
    have len' : xs.length < 6 := by simp only [List.length_cons] at len; omega
    obtain ⟨w,i,hi,hrep⟩ := ih (by omega)
    let ys := moves w xs
    have hlen : ys.length = xs.length := (perm_moves w xs).length_eq
    let edges := ys.map (fun y => rel G y x)
    let e := pack edges
    have he : e < 3^xs.length := by simpa [e,edges,hlen] using pack_lt edges
    have hu : unpack xs.length e = edges := by simpa [e,edges,hlen] using unpack_pack edges
    have hg : extend (t.rep xs.length i) (unpack xs.length e) = sampled G (x::ys) := by
      rw [hu, ← hrep, sampled_cons]
    have hc := steps xs.length len' i hi e he
    simp only [step, hg] at hc
    split at hc
    · rw [triangle_sampled G free] at hc; contradiction
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      let key := t.entry xs.length i e - 216
      let u := t.word (xs.length+1) (key%720)
      refine ⟨w.map Nat.succ ++ u, key/720, hc.1, ?_⟩
      rw [show moves (w.map Nat.succ ++ u) (x :: xs) = moves u (moves (w.map Nat.succ) (x::xs)) by simp [moves, List.foldl_append]]
      rw [moves_cons, ← move_sampled]
      exact hc.2

end CaccettaHaggkvist.Canon6
