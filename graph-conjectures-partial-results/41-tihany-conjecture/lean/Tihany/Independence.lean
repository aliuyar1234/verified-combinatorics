import Tihany.Defs

namespace Tihany.Solution

variable {n : Nat} {G : FinGraph n}

/-- Every set of pairwise nonadjacent vertices has at most a elements. -/
def IndependenceAtMost (G : FinGraph n) (a : Nat) : Prop :=
  ∀ L : List (Fin n), L.Nodup →
    (∀ x ∈ L, ∀ y ∈ L, G.adj x y = false) → L.length ≤ a

private theorem capacity {a : Nat} (bound : IndependenceAtMost G a)
    (color : Fin n → Nat) (k : Nat) (L : List (Fin n)) (unique : L.Nodup)
    (range : ∀ v ∈ L, color v < k)
    (proper : ∀ x ∈ L, ∀ y ∈ L, G.adj x y = true → color x ≠ color y) :
    L.length ≤ k*a := by
  induction k generalizing L with
  | zero =>
    cases L with
    | nil => simp
    | cons v tail => have := range v (by simp); omega
  | succ k ih =>
    let p (x : Fin n) := decide (color x = k)
    have large := bound (L.filter p) (List.Pairwise.filter p unique) (by
      intro x hx y hy
      have a := List.mem_filter.mp hx
      have b := List.mem_filter.mp hy
      have same : color x = color y := (of_decide_eq_true a.2).trans (of_decide_eq_true b.2).symm
      cases e : G.adj x y with
      | false => rfl
      | true => exact False.elim (proper x a.1 y b.1 e same))
    let q (x : Fin n) := !p x
    have small := ih (L.filter q) (List.Pairwise.filter q unique) (by
      intro x hx
      obtain ⟨mem,h⟩ := List.mem_filter.mp hx
      have ne : color x ≠ k := by simpa [q,p] using h
      have := range x mem
      omega) (fun x hx y hy => proper x (List.mem_filter.mp hx).1 y (List.mem_filter.mp hy).1)
    have len : L.length = (L.filter p).length + (L.filter q).length := by
      simpa [List.countP_eq_length_filter,q] using List.length_eq_countP_add_countP p (l := L)
    rw [Nat.succ_mul]
    omega

private theorem interval_lower {a m s : Nat} (bound : IndependenceAtMost G a)
    (f : Fin m → Fin n) (inj : ∀ i j, i ≠ j → f i ≠ f j)
    {S : Fin n → Bool} (mem : ∀ i, S (f i) = true) (long : s*a < m) :
    G.ChromaticOnAtLeast S (s+1) := by
  intro c hc ⟨col,proper⟩
  let color (x : Fin n) : Nat := if h : S x = true then (col ⟨x,h⟩).val else 0
  let L := (List.finRange m).map f
  have inside (x) (hx : x ∈ L) : S x = true := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact mem i
  have size := capacity bound color c L ((List.nodup_finRange m).map f inj)
    (fun x hx => by simp [color,inside x hx])
    (by intro x hx y hy e; simp [color,inside x hx,inside y hy]; exact fun eq => proper ⟨x,inside x hx⟩ ⟨y,inside y hy⟩ e (Fin.ext eq))
  have len : L.length = m := by simp [L]
  have le := Nat.mul_le_mul_right a (show c≤s by omega)
  omega

/-- Balogh–Kostochka–Prince–Stiebitz, Lemma 2.4, in size-bound form:
    split into intervals too large for the respective smaller palettes. -/
theorem split_of_independence_bound (G : FinGraph n) (a s t : Nat)
    (bound : IndependenceAtMost G a) (size : s*a+t*a+2 ≤ n) :
    G.IsTihanySplittable (s+1) (t+1) := by
  let cut := s*a+1
  let S (x : Fin n) := decide (x.val < cut)
  let f (i : Fin (s*a+1)) : Fin n := ⟨i.val,by omega⟩
  let g (j : Fin (t*a+1)) : Fin n := ⟨cut+j.val,by dsimp [cut]; omega⟩
  refine ⟨S,interval_lower bound f ?_ ?_ (by omega), interval_lower bound g ?_ ?_ (by omega)⟩
  · intro i j ne eq
    exact ne (Fin.ext (congrArg (Fin.val (n := n)) eq))
  · intro i
    exact decide_eq_true i.isLt
  · intro i j ne eq
    have h := congrArg (Fin.val (n := n)) eq
    exact ne (Fin.ext (Nat.add_left_cancel (show cut+i.val=cut+j.val from h)))
  · intro j
    simp [S,g]

end Tihany.Solution
