import Folkman.Triangular

namespace Folkman.Solution.Triangular
open Gram

def pivotBlock (n : Nat) (a u : Nat → Nat → Int) (group : Nat → Nat) (d : Int) (i j : Nat) : Int :=
  if group i = group j then d * action n a u i j else 0

/-- An orbit can be eliminated as a whole. Only its diagonal block needs a
separate lower bound. Products below the block diagonal are never checked. -/
theorem block_positive (n : Nat) (a u : Nat → Nat → Int) (group : Nat → Nat) (d b e : Int)
    (hd : 0 < d) (hb : 0 ≤ b) (he : 0 ≤ e)
    (sym : ∀ i < n, ∀ j < n, a i j = a j i)
    (diag : ∀ i < n, u i i = d) (tri : ∀ i < n, ∀ j < i, u i j = 0)
    (support : ∀ k < n, ∀ i < n, group i ≤ group k → k ≠ i → u k i = 0)
    (bound : ∀ k < n, ∀ i < n, -b ≤ u k i ∧ u k i ≤ b)
    (res : ∀ k < n, ∀ j < n, group k < group j → -e ≤ action n a u k j ∧ action n a u k j ≤ e)
    (piv : ∀ y, n*(n*(b*e))*total (List.range n) (fun i => y i*y i) ≤
      form (List.range n) (pivotBlock n a u group d) y) (x : Nat → Int) : 0 ≤ form (List.range n) a x := by
  let g := congruent n a u
  let p := pivotBlock n a u group d
  let q := (n : Int)*(b*e)
  have be := Int.mul_nonneg hb he
  have front (i j : Nat) (hi : i < n) (hj : j < n) (le : group i ≤ group j) :
      -q ≤ g i j-p i j ∧ g i j-p i j ≤ q := by
    let f := fun k => u k i*action n a u k j
    have err := abs_total (List.range n) (fun k => f k - (if i=k then p i j else 0)) (b*e) (by
      intro k hk; have kn := List.mem_range.mp hk
      by_cases ki : k = i
      · subst k; simp only [↓reduceIte]; unfold p pivotBlock; split
        · unfold f; rw [diag i hi,Int.sub_self]; omega
        · rename_i ne; exact (by simpa only [Int.sub_zero] using abs_prod hb he (bound i hi i hi) (res i hi j hj (by omega)))
      · simp only [Ne.symm ki,↓reduceIte,Int.sub_zero]; unfold f
        by_cases ord : group k < group i
        · exact abs_prod hb he (bound k kn i hi) (res k kn j hj (by omega))
        · rw [support k kn i hi (by omega) ki,Int.zero_mul]; omega)
    have sub (s : List Nat) (f h : Nat → Int) : total s (fun k => f k-h k) = total s f-total s h := by
      induction s with
      | nil => simp [total]
      | cons a s ih => change f a-h a+total s _ = f a+total s f-(h a+total s h); rw [ih]; omega
    rw [sub,point_mass _ i _ List.nodup_range,List.length_range] at err
    change -((n : Int)*(b*e)) ≤ total (List.range n) f - p i j ∧ total (List.range n) f - p i j ≤ (n : Int)*(b*e)
    simpa only [List.mem_range.mpr hi,↓reduceIte] using err
  let r := fun i j => g i j - p i j
  have rem := fun y => residual_bound (List.range n) r (fun _ _ => q) y (n*q) (by
    intro i hi j hj; have il := List.mem_range.mp hi; have jl := List.mem_range.mp hj
    by_cases h : group i ≤ group j
    · exact front i j il jl h
    · have h' := front j i jl il (by omega)
      have eq := congruent_symm n a u sym i j
      dsimp [r,g,p,pivotBlock] at h' ⊢
      simp only [show group j ≠ group i by omega,↓reduceIte,Int.sub_zero] at h'
      simpa only [show group i ≠ group j by omega,↓reduceIte,Int.sub_zero,eq] using h') (by
    intro i _; rw [sum_const,List.length_range]; grind)
  apply of_congruence n a u d hd diag tri _ x
  intro y
  rw [← transform_form (List.range n) (List.range n) u a y]; simp only [← congruent_eq]
  change 0 ≤ form (List.range n) g y
  have entry (i j : Nat) : y i*g i j*y j = y i*r i j*y j + y i*p i j*y j := by dsimp [r]; grind
  have eq : form (List.range n) g y = form (List.range n) r y + form (List.range n) p y := by
    unfold form; simp only [entry,sum_add]
  have h := rem y; rw [Int.mul_assoc 2] at h
  have lower := piv y
  change n*q*total (List.range n) (fun i => y i*y i) ≤ form (List.range n) p y at lower
  rw [eq]; omega

end Folkman.Solution.Triangular
