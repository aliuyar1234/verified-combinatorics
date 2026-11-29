import CaccettaHaggkvist.Symmetry6

namespace CaccettaHaggkvist.Canon6
open Density

abbrev Grid := Fin 6 → Fin 6 → Nat

def nsum (xs : List α) (f : α → Nat) : Nat := (xs.map f).sum

def evalBase (base : Nat) (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => base * evalBase base f n + f n

def laneSum (base : Nat) (f : Nat → Int) : Nat → Nat → Int
  | 0,_ => 0
  | n+1, v => laneSum base f n (v/base) + f (v%base)

theorem laneSum_evalBase {base} (hb : 0 < base) (f : Nat → Nat) (score : Nat → Int)
    (n : Nat) (h : ∀ i < n, f i < base) :
    laneSum base score n (evalBase base f n) = s (List.range n) (fun i => score (f i)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hn := h n (by omega)
    have hm := Nat.mod_eq_of_lt hn
    have hd := Nat.div_eq_of_lt hn
    simp only [evalBase, laneSum,
      Nat.mul_add_mod_self_left, hm, Nat.mul_add_div hb, hd, Nat.add_zero,
      List.range_succ, s, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, Int.add_zero]
    exact congrArg (· + score (f n)) (ih (fun i hi => h i (by omega)))

structure GridLinear (F : Grid → Nat) : Prop where
  zero : F (fun _ _ => 0) = 0
  add : ∀ a b : Grid, F (fun i j => a i j+b i j) = F a + F b
  mul : ∀ (c : Nat) (a : Grid), F (fun i j => c*a i j) = c*F a

theorem linear_zero : GridLinear (fun _ => 0) :=
  ⟨rfl, fun _ _ => rfl, fun c _ => (Nat.mul_zero c).symm⟩

theorem linear_entry (i j : Fin 6) : GridLinear (fun m => m i j) :=
  ⟨rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem linear_add {f g : Grid → Nat} (hf : GridLinear f) (hg : GridLinear g) :
    GridLinear (fun m => f m + g m) := by
  constructor
  · simp [hf.zero, hg.zero]
  · intro a b; rw [hf.add, hg.add]; omega
  · intro c a; rw [hf.mul, hg.mul, Nat.mul_add]

theorem linear_scale {f : Grid → Nat} (hf : GridLinear f) (z : Nat) :
    GridLinear (fun m => z*f m) := by
  constructor
  · rw [hf.zero, Nat.mul_zero]
  · intro a b; rw [hf.add, Nat.mul_add]
  · intro c a; rw [hf.mul]; ac_rfl

theorem linear_evalBase {f : Nat → Grid → Nat} (hf : ∀ i, GridLinear (f i))
    (base n : Nat) : GridLinear (fun m => evalBase base (fun i => f i m) n) := by
  induction n with
  | zero => exact linear_zero
  | succ n ih => exact linear_add (linear_scale ih base) (hf n)

private theorem linear_sum {F : Grid → Nat} (h : GridLinear F) (xs : List α) (f : α → Grid) :
    F (fun i j => nsum xs (fun k => f k i j)) = nsum xs (fun k => F (f k)) := by
  induction xs with
  | nil => exact h.zero
  | cons a xs ih =>
    change F (fun i j => f a i j + nsum xs _) = F (f a) + nsum xs _
    rw [h.add, ih]

private def vertices := List.finRange 6

private theorem sum_pick (x : Fin 6) (f : Fin 6 → Nat) :
    nsum vertices (fun i => if i=x then f i else 0) = f x := by
  rcases x with ⟨k,hk⟩
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 => simp +decide [vertices, List.finRange, nsum]
  | n+6 => omega

def unitGrid (i j : Fin 6) : Grid := fun x y => if i=x ∧ j=y then 1 else 0

theorem linear_cells {F : Grid → Nat} (h : GridLinear F) (m : Grid) :
    F m = nsum vertices (fun i => nsum vertices (fun j => m i j * F (unitGrid i j))) := by
  have expand : m = fun x y => nsum vertices (fun i => nsum vertices
      (fun j => m i j * unitGrid i j x y)) := by
    funext x y
    have inner (i) : nsum vertices (fun j => m i j * unitGrid i j x y) =
        (if i=x then m i y else 0) := by
      by_cases eq : i=x
      · rw [if_pos eq, ← sum_pick y (m i)]
        apply congrArg (nsum vertices)
        funext j
        by_cases hj : j = y <;> simp [unitGrid, eq, hj]
      · simp [unitGrid, eq, nsum, List.map_const']
    simp only [inner, sum_pick]
  conv => lhs; rw [expand]
  rw [linear_sum h]
  congr 1; funext i
  rw [linear_sum h]
  congr 1; funext j
  exact h.mul _ _

/-- All tables below act on the six positions of a tuple. -/
def slot (m : Matrix) : Grid := fun i j => trit (cell m i j)

def origin (p : Nat) (i : Fin 6) : Fin 6 :=
  ((moves (tables.word 6 p) (List.finRange 6))[i.val]?).getD 0

def reorderGrid (p : Nat) (m : Grid) : Grid := fun i j => m (origin p i) (origin p j)

private theorem moves_map' (w : List Nat) (xs : List α) (f : α → β) :
    moves w (xs.map f) = (moves w xs).map f := by
  induction w generalizing xs with
  | nil => rfl
  | cons i w ih =>
    change moves w (swapAt i (xs.map f)) = (moves w (swapAt i xs)).map f
    rw [← map_swapAt, ih]

private theorem root_grid {n} (G : OrientedGraph n) (f : Fin 6 → Fin n) (i j : Fin 6) :
    slot (sampled G ((List.finRange 6).map f)) i j = trit (FlagCertificate.rel G (f i) (f j)) := by
  simp [slot, cell, sampled, i.isLt, j.isLt]

theorem grid_move {n} (G : OrientedGraph n) (f : Fin 6 → Fin n) (p : Nat) :
    slot (moveMatrix (tables.word 6 p) (sampled G ((List.finRange 6).map f))) =
    reorderGrid p (slot (sampled G ((List.finRange 6).map f))) := by
  rw [move_sampled, moves_map']
  funext i j
  let v := moves (tables.word 6 p) (List.finRange 6)
  have len : v.length = 6 := (perm_moves ..).length_eq.trans (List.length_finRange ..)
  have hi : i.val < v.length := by rw [len]; exact i.isLt
  have hj : j.val < v.length := by rw [len]; exact j.isLt
  simp [slot, cell, sampled, reorderGrid, origin, ← show v = moves (tables.word 6 p) (List.finRange 6) from rfl,
    hi, hj, i.isLt, j.isLt, List.getElem?_eq_getElem]

end CaccettaHaggkvist.Canon6
