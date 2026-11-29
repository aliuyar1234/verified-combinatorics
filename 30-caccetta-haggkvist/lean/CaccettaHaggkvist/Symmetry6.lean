import CaccettaHaggkvist.Canon6Tables
import CaccettaHaggkvist.FlagProof6

namespace CaccettaHaggkvist.Canon6
open Density

def orders (xs : List α) := (List.range 720).map fun i => moves (tables.word 6 i) xs

private theorem moves_map (w : List Nat) (xs : List α) (f : α → β) :
    moves w (xs.map f) = (moves w xs).map f := by
  induction w generalizing xs with
  | nil => rfl
  | cons i w ih =>
    change moves w (swapAt i (xs.map f)) = (moves w (swapAt i xs)).map f
    rw [← map_swapAt, ih]

private theorem orders_map (xs : List α) (f : α → β) :
    orders (xs.map f) = (orders xs).map (List.map f) := by
  simp [orders, moves_map, List.map_map, Function.comp_def]

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem swap_empty (i : Nat) : swapAt i ([] : List α) = [] := by cases i <;> rfl
private theorem swap_single (i : Nat) (a : α) : swapAt i [a] = [a] := by
  cases i <;> simp [swapAt, swap_empty]

private theorem order0 : (orders (swapAt 0 (List.range 6))).Perm (orders (List.range 6)) := by decide +kernel
private theorem order1 : (orders (swapAt 1 (List.range 6))).Perm (orders (List.range 6)) := by decide +kernel
private theorem order2 : (orders (swapAt 2 (List.range 6))).Perm (orders (List.range 6)) := by decide +kernel
private theorem order3 : (orders (swapAt 3 (List.range 6))).Perm (orders (List.range 6)) := by decide +kernel
private theorem order4 : (orders (swapAt 4 (List.range 6))).Perm (orders (List.range 6)) := by decide +kernel

private theorem order_perm (j : Nat) :
    (orders (swapAt j (List.range 6))).Perm (orders (List.range 6)) := by
  cases j with
  | zero => exact order0
  | succ j => cases j with
    | zero => exact order1
    | succ j => cases j with
      | zero => exact order2
      | succ j => cases j with
        | zero => exact order3
        | succ j => cases j with
          | zero => exact order4
          | succ j =>
            change (orders (0 :: 1 :: 2 :: 3 :: 4 :: swapAt j [5])).Perm _
            rw [swap_single]
            rfl

private theorem orders_swap {α} (xs : List α) (hlen : xs.length = 6) (j : Nat) :
    (orders (swapAt j xs)).Perm (orders xs) := by
  have les : 0 < xs.length := by omega
  let f (i : Nat) := xs[i]?.getD xs[0]
  have hm : (List.range 6).map f = xs := by
    apply List.ext_getElem
    · simp [hlen]
    · intro i hi hj
      simp [f, List.getElem?_eq_getElem hj]
  conv => lhs; rw [← hm, ← map_swapAt, orders_map]
  conv => rhs; rw [← hm, orders_map]
  exact (order_perm j).map (List.map f)

private theorem sum_perm {xs ys : List α} (h : xs.Perm ys) (f : α → Int) : s xs f = s ys f := by
  induction h with
  | nil => rfl
  | cons a _ ih => exact congrArg (f a + ·) ih
  | swap a b l => simp [s]; omega
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

def symmetricScore (raw : Matrix → Int) (g : Matrix) :=
  s (List.range 720) (fun i => raw (moveMatrix (tables.word 6 i) g))

theorem symmetric_sample {n} (G : OrientedGraph n) (raw : Matrix → Int) (xs : List (Fin n)) :
    symmetricScore raw (sampled G xs) = s (orders xs) (fun v => raw (sampled G v)) := by
  simp [symmetricScore, orders, s, List.map_map, Function.comp_def, move_sampled]

theorem symmetric_moves {n} (G : OrientedGraph n) (raw : Matrix → Int) (w)
    (xs : List (Fin n)) (h : xs.length = 6) :
    symmetricScore raw (sampled G (moves w xs)) = symmetricScore raw (sampled G xs) := by
  induction w generalizing xs with
  | nil => rfl
  | cons j w ih =>
    change symmetricScore raw (sampled G (moves w (swapAt j xs))) = _
    rw [ih _ ((perm_swapAt j xs).length_eq.trans h), symmetric_sample, symmetric_sample]
    exact sum_perm (orders_swap xs h j) _

def sampleTotal (l : List α) (f : List α → Int) :=
  total6 l (fun a b c d e k => f [a,b,c,d,e,k])

theorem sampleTotal_swap (l : List α) (f : List α → Int) (j : Nat) :
    sampleTotal l (fun xs => f (swapAt j xs)) = sampleTotal l f := by
  unfold sampleTotal total6
  cases j with
  | zero => apply s_comm
  | succ j =>
    congr 1; funext a
    cases j with
    | zero => apply s_comm
    | succ j =>
      congr 1; funext b
      cases j with
      | zero => apply s_comm
      | succ j =>
        congr 1; funext c
        cases j with
        | zero => apply s_comm
        | succ j =>
          congr 1; funext d
          cases j with
          | zero => apply s_comm
          | succ j =>
            simp only [swapAt, swap_single]

theorem sampleTotal_moves (l : List α) (f : List α → Int) (w : List Nat) :
    sampleTotal l (fun xs => f (moves w xs)) = sampleTotal l f := by
  induction w with
  | nil => rfl
  | cons j w ih =>
    exact (sampleTotal_swap l (fun xs => f (moves w xs)) j).trans ih

theorem total_symmetric_nonnegative {n} (G : OrientedGraph n) (raw : Matrix → Int)
    (l : List (Fin n)) (h : 0 ≤ sampleTotal l (fun xs => raw (sampled G xs))) :
    0 ≤ sampleTotal l (fun xs => symmetricScore raw (sampled G xs)) := by
  apply total6_rows
  intro i _
  change 0 ≤ sampleTotal l (fun xs => raw (moveMatrix (tables.word 6 i) (sampled G xs)))
  simp only [move_sampled]
  exact (sampleTotal_moves l (fun xs => raw (sampled G xs)) _).symm ▸ h

end CaccettaHaggkvist.Canon6
