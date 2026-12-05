import Folkman.BlockTriangular
import Folkman.SparseCertificate

namespace Folkman.Solution.OrbitMatrix
open Gram Triangular PackedLanes SparseCertificate

def period := 13
abbrev Shift := Fin 13
def shifts := List.finRange 13
def difference (r s : Shift) : Shift := ⟨(s.val+13-r.val)%13,Nat.mod_lt _ (by decide)⟩
def plus (r s : Shift) : Shift := ⟨(r.val+s.val)%13,Nat.mod_lt _ (by decide)⟩
def orbit (i : Nat) := i/13
def phase (i : Nat) : Shift := ⟨i%13,Nat.mod_lt _ (by decide)⟩
def index (i : Nat) (r : Shift) := 13*i+r.val

theorem index_decode (i : Nat) : index (orbit i) (phase i) = i := by dsimp [orbit,phase,index]; omega
@[simp] theorem orbit_index (i : Nat) (r : Shift) : orbit (index i r) = i := by dsimp [orbit,index]; omega
@[simp] theorem phase_index (i : Nat) (r : Shift) : phase (index i r) = r := by apply Fin.ext; dsimp [phase,index]; omega
@[simp] theorem diff_zero (r : Shift) : difference 0 r = r := by decide +kernel +revert
@[simp] theorem diff_self (r : Shift) : difference r r = 0 := by decide +kernel +revert
private theorem delta_eq (r a s : Shift) : difference (plus r a) s = difference a (difference r s) := by decide +kernel +revert
private theorem plus_diff (r s : Shift) : plus r (difference r s) = s := by decide +kernel +revert
private theorem diff_plus (r s : Shift) : difference r (plus r s) = s := by decide +kernel +revert

theorem total_map (s : List α) (f : α → β) (g : β → Int) :
    total (s.map f) g = total s (fun k => g (f k)) := by simp [total,List.map_map,Function.comp_def]

theorem total_perm {xs ys : List α} (perm : xs.Perm ys) (f : α → Int) : total xs f = total ys f := by
  induction perm with
  | nil => rfl
  | cons a _ ih => unfold total at *; simp [ih]
  | swap => simp [total,Int.add_left_comm]
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

private theorem shifted (r : Shift) : (shifts.map (plus r)).Perm shifts := by decide +kernel +revert
private theorem flipped (r : Shift) : (shifts.map (fun k => difference k r)).Perm shifts := by decide +kernel +revert

theorem sum_rot (r : Shift) (f : Shift → Int) : total shifts (fun k => f (plus r k)) = total shifts f :=
  (total_map shifts (plus r) f).symm.trans (total_perm (shifted r) f)

theorem sum_flip (r : Shift) (f : Shift → Int) : total shifts (fun k => f (difference k r)) = total shifts f :=
  (total_map shifts _ f).symm.trans (total_perm (flipped r) f)

theorem sum_indices (n : Nat) (f : Nat → Int) :
    total (List.range (13*n)) f = total (List.range n) (fun k => total shifts (fun s => f (index k s))) := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [Nat.mul_succ,List.range_add,List.range_succ (n := n)]
    have app (a b : List Nat) (g : Nat → Int) : total (a++b) g = total a g + total b g := by simp [total]
    rw [app,app,ih,total_map]; congr 1
    have nums : List.range 13 = shifts.map Fin.val := by decide +kernel
    rw [nums,total_map]; simp [total,index,Nat.add_comm]

structure Term where
  target : Nat
  offset : Shift
  weight : Int
  deriving DecidableEq, Inhabited, Repr

abbrev Rows := Nat → List Term

def coeff (r : List Term) (j : Nat) (d : Shift) : Int := total r fun t =>
  if t.target=j ∧ t.offset=d then t.weight else 0

def matrix (r : Rows) (cls : Nat → Nat) (c : Int) (i j : Nat) :=
  coeff (r (orbit i)) (orbit j) (difference (phase i) (phase j)) +
  (if cls (orbit i) = cls (orbit j) then c else 0)

abbrev Values := Shift → Nat → Nat → Int

def lift (v : Values) (i j : Nat) := v (difference (phase i) (phase j)) (orbit i) (orbit j)

def groupSum (n : Nat) (cls : Nat → Nat) (v : Values) (g j : Nat) :=
  total (List.range n) fun k => if cls k=g then total shifts (fun s => v s k j) else 0

def product (n : Nat) (r : Rows) (cls : Nat → Nat) (c : Int) (v : Values) (i : Nat) (d : Shift) (j : Nat) :=
  total (r i) (fun t => t.weight * v (difference t.offset d) t.target j) + c*groupSum n cls v (cls i) j

theorem sparse_apply (n : Nat) (terms : List Term) (v : Values)
    (r s : Shift) (j : Nat) (target : ∀ t ∈ terms, t.target < n) :
    total (List.range n) (fun k => total shifts (fun l =>
      coeff terms k (difference r l) * v (difference l s) k j)) =
    total terms (fun t => t.weight * v (difference t.offset (difference r s)) t.target j) := by
  induction terms with
  | nil => simp only [coeff,show total ([] : List Term) = (fun _ => 0) by rfl,Int.zero_mul,sum_const,Int.mul_zero]
  | cons t ts ih =>
    have small := target t (by simp)
    have term (k : Nat) (l : Shift) : coeff (t::ts) k (difference r l) * v (difference l s) k j =
        (if t.target=k then (if plus r t.offset=l then t.weight*v (difference t.offset (difference r s)) t.target j else 0) else 0) +
        coeff ts k (difference r l)*v (difference l s) k j := by
      change ((if t.target=k ∧ t.offset=difference r l then t.weight else 0)+coeff ts k (difference r l))*_ = _
      have eq : t.offset = difference r l ↔ plus r t.offset=l :=
        ⟨fun h => h ▸ plus_diff r l,fun h => h ▸ (diff_plus r t.offset).symm⟩
      by_cases a : t.target=k <;> by_cases b : plus r t.offset=l <;> simp [eq,a,b,Int.add_mul]
      subst k; subst l; rw [delta_eq]
    have sum (k : Nat) : total shifts (fun l => if t.target=k then (if plus r t.offset=l then
        t.weight*v (difference t.offset (difference r s)) t.target j else 0) else 0) =
        (if t.target=k then t.weight*v (difference t.offset (difference r s)) t.target j else 0) := by
      by_cases h : t.target=k
      · simp only [h,↓reduceIte]; rw [point_mass shifts _ _ (by decide +kernel)]; simp [shifts]
      · simp [h,sum_const]
    simp only [term,sum_add,sum,point_mass _ _ _ List.nodup_range,List.mem_range.mpr small,↓reduceIte,ih (fun u hu => target u (by simp [hu]))]
    rfl

theorem action_eq (n : Nat) (r : Rows) (cls : Nat → Nat) (c : Int) (v : Values)
    (i j : Nat) (a b : Shift) (target : ∀ t ∈ r i, t.target<n) :
    action (13*n) (matrix r cls c) (lift v) (index i a) (index j b) = product n r cls c v i (difference a b) j := by
  unfold action; rw [sum_indices]; simp only [matrix,lift,orbit_index,phase_index,Int.add_mul,sum_add]
  rw [sparse_apply _ _ _ _ _ _ target]
  unfold product groupSum; congr 1; rw [← sum_mul]; apply total_congr; intro k _
  by_cases eq : cls k = cls i
  · simp only [eq,↓reduceIte,sum_mul]; rw [sum_flip b (fun s => v s k j)]
  · simp [eq,Ne.symm eq,sum_const]

end Folkman.Solution.OrbitMatrix
