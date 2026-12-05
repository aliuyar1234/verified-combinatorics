import Folkman.Gram

namespace Folkman.Solution.Triangular
open Gram

theorem total_congr (s : List α) {f g : α → Int}
    (h : ∀ i ∈ s, f i = g i) : total s f = total s g := by
  unfold total
  rw [List.map_congr_left h]

theorem sum_const (s : List α) (c : Int) : total s (fun _ => c) = s.length * c := by
  induction s with
  | nil => simp [total]
  | cons a s ih => change c + total s _ = _; rw [ih]; simp [Int.add_mul,Int.add_comm]

/-- An upper triangular integer matrix with a fixed positive diagonal spans every
integer vector after scaling. The multiplier can depend on the dimension. -/
theorem span (n : Nat) (u : Nat → Nat → Int) (d : Int) (hd : 0 < d)
    (diag : ∀ i < n, u i i = d) (tri : ∀ i < n, ∀ j < i, u i j = 0)
    (x : Nat → Int) : ∃ c : Int, 0 < c ∧ ∃ y : Nat → Int,
      ∀ i < n, total (List.range n) (fun j => u i j * y j) = c * x i := by
  induction n generalizing x with
  | zero => exact ⟨1,by decide,x,by omega⟩
  | succ n ih =>
    let v := fun i => d * x i - u i n * x n
    obtain ⟨c,hc,y,hy⟩ := ih (fun i hi => diag i (by omega))
      (fun i hi => tri i (by omega)) v
    let z := fun j => if j = n then c * x n else y j
    refine ⟨c*d,Int.mul_pos hc hd,z,?_⟩
    intro i hi
    rw [List.range_succ]
    change ((List.range n ++ [n]).map _).sum = _
    simp only [List.map_append,List.map_cons,List.map_nil,List.sum_append,List.sum_cons,List.sum_nil,
      Int.add_zero]
    change total (List.range n) (fun j => u i j*z j) + u i n*z n = _
    have hz : total (List.range n) (fun j => u i j*z j) = total (List.range n) (fun j => u i j*y j) := by
      apply total_congr; intro j hj; have := List.mem_range.mp hj; simp [z,show j ≠ n by omega]
    rw [hz]; simp only [z,ite_true]
    by_cases e : i = n
    · subst i
      have zero : total (List.range n) (fun j => u n j*y j) = 0 := by
        rw [total_congr _ (g := fun _ => 0) (fun j hj => by rw [tri n (by omega) j (List.mem_range.mp hj),Int.zero_mul]),sum_const,Int.mul_zero]
      rw [zero,diag n (by omega)]; grind
    · rw [hy i (by omega)]; dsimp [v]; grind

/-- To check positivity it suffices to check a congruence by an integer upper
triangular matrix with positive constant diagonal. -/
theorem of_congruence (n : Nat) (a u : Nat → Nat → Int) (d : Int) (hd : 0 < d)
    (diag : ∀ i < n, u i i = d) (tri : ∀ i < n, ∀ j < i, u i j = 0)
    (pos : ∀ y : Nat → Int, 0 ≤ form (List.range n) a (fun i => total (List.range n) (fun j => u i j*y j)))
    (x : Nat → Int) : 0 ≤ form (List.range n) a x := by
  obtain ⟨c,hc,y,hy⟩ := span n u d hd diag tri x
  have p := pos y
  have eq : form (List.range n) a (fun i => total (List.range n) (fun j => u i j*y j)) =
      (c*c)*form (List.range n) a x := by
    unfold form
    conv => rhs; rw [← sum_mul]
    apply total_congr; intro i hi
    conv => rhs; rw [← sum_mul]
    apply total_congr; intro j hj
    dsimp only
    rw [hy i (List.mem_range.mp hi),hy j (List.mem_range.mp hj)]; grind
  rw [eq] at p
  exact Int.nonneg_of_mul_nonneg_right p (Int.mul_pos hc hc)

def action (n : Nat) (a u : Nat → Nat → Int) (i j : Nat) :=
  total (List.range n) fun k => a i k * u k j

def congruent (n : Nat) (a u : Nat → Nat → Int) (i j : Nat) :=
  total (List.range n) fun k => u k i * action n a u k j

theorem congruent_eq (n : Nat) (a u : Nat → Nat → Int) (i j : Nat) :
    congruent n a u i j = total (List.range n) (fun k => total (List.range n)
      (fun l => u k i * a k l * u l j)) := by
  unfold congruent action
  apply total_congr; intro k _
  rw [← sum_mul]; simp [Int.mul_assoc]

theorem congruent_symm (n : Nat) (a u : Nat → Nat → Int)
    (sym : ∀ i < n, ∀ j < n, a i j = a j i) (i j : Nat) :
    congruent n a u i j = congruent n a u j i := by
  rw [congruent_eq,congruent_eq,sum_swap]
  apply total_congr; intro k hk
  apply total_congr; intro l hl
  rw [sym l (List.mem_range.mp hl) k (List.mem_range.mp hk)]; grind

theorem abs_total (s : List α) (f : α → Int) (c : Int)
    (h : ∀ i ∈ s, -c ≤ f i ∧ f i ≤ c) :
    -(s.length*c) ≤ total s f ∧ total s f ≤ s.length*c := by
  have lo := sum_mono s (fun i hi => (h i hi).1)
  have up := sum_mono s (fun i hi => (h i hi).2)
  rw [sum_const] at lo up
  exact ⟨by simpa [Int.mul_neg] using lo,up⟩

theorem abs_prod {a b c d : Int} (_hc : 0 ≤ c) (_hd : 0 ≤ d)
    (ha : -c ≤ a ∧ a ≤ c) (hb : -d ≤ b ∧ b ≤ d) :
    -(c*d) ≤ a*b ∧ a*b ≤ c*d := by
  have h₁ := Int.mul_nonneg (show 0 ≤ c+a by omega) (show 0 ≤ d+b by omega)
  have h₂ := Int.mul_nonneg (show 0 ≤ c-a by omega) (show 0 ≤ d-b by omega)
  have h₃ := Int.mul_nonneg (show 0 ≤ c+a by omega) (show 0 ≤ d-b by omega)
  have h₄ := Int.mul_nonneg (show 0 ≤ c-a by omega) (show 0 ≤ d+b by omega)
  grind

/-- Checking the upper half of the sparse product `a*u` certifies the dense
congruence. Each off-diagonal entry is bounded using triangular support. -/
theorem sparse_positive (n : Nat) (a u : Nat → Nat → Int) (d b e p : Int)
    (hd : 0 < d) (hb : 0 ≤ b) (he : 0 ≤ e)
    (sym : ∀ i < n, ∀ j < n, a i j = a j i)
    (diag : ∀ i < n, u i i = d) (tri : ∀ i < n, ∀ j < i, u i j = 0)
    (bound : ∀ i < n, ∀ j < n, -b ≤ u i j ∧ u i j ≤ b)
    (res : ∀ i < n, ∀ j < n, i < j → -e ≤ action n a u i j ∧ action n a u i j ≤ e)
    (piv : ∀ j < n, p ≤ action n a u j j)
    (budget : (n+1 : Int)*(n*b*e) ≤ d*p) (x : Nat → Int) : 0 ≤ form (List.range n) a x := by
  let g := congruent n a u
  let q := (n : Int)*(b*e)
  have be := Int.mul_nonneg hb he
  have hq : 0 ≤ q := Int.mul_nonneg (by omega) be
  have off (i j : Nat) (hi : i < n) (hj : j < n) (ij : i < j) : -q ≤ g i j ∧ g i j ≤ q := by
    apply (by simpa [g,q,congruent] using (abs_total (List.range n) (fun k => u k i*action n a u k j) (b*e)))
    intro k kn
    by_cases ki : k ≤ i
    · exact abs_prod hb he (bound k kn i hi) (res k kn j hj (by omega))
    · rw [tri k kn i (by omega),Int.zero_mul]; omega
  have diagonal (j : Nat) (hj : j < n) : n*q ≤ g j j := by
    let f := fun k => u k j*action n a u k j
    have err := (abs_total (List.range n) (fun k => f k - (if j=k then f j else 0)) (b*e) (by
      intro k hk; have kn := List.mem_range.mp hk
      by_cases kj : k = j
      · subst k; simp [be]
      · simp only [Ne.symm kj,↓reduceIte,Int.sub_zero]; unfold f
        by_cases lt : k < j
        · exact abs_prod hb he (bound k kn j hj) (res k kn j hj lt)
        · rw [tri k kn j (by omega),Int.zero_mul]; omega)).1
    have sub (s : List Nat) (f h : Nat → Int) : total s (fun k => f k-h k) = total s f-total s h := by
      induction s with
      | nil => simp [total]
      | cons a s ih => change f a-h a+total s _ = f a+total s f-(h a+total s h); rw [ih]; omega
    rw [sub,point_mass _ j _ List.nodup_range,List.length_range] at err
    simp only [List.mem_range.mpr hj,↓reduceIte] at err
    change _ ≤ total (List.range n) f
    have val := Int.mul_le_mul_of_nonneg_left (piv j hj) (Int.le_of_lt hd)
    change d*p ≤ d*action n a u j j at val
    have fj : f j = d*action n a u j j := by simp [f,diag j hj]
    rw [fj] at err; dsimp [q]; grind
  apply of_congruence n a u d hd diag tri _ x
  intro y
  rw [← transform_form (List.range n) (List.range n) u a y]
  simp only [← congruent_eq]
  let r := fun i j => if i=j then (0 : Int) else g i j
  have residual := residual_bound (List.range n) r (fun _ _ => q) y (n*q) (by
    intro i hi j hj; have il := List.mem_range.mp hi; have jl := List.mem_range.mp hj
    unfold r; split
    · omega
    · rename_i ne; by_cases h : i < j
      · exact off i j il jl h
      · rw [show g i j = g j i from congruent_symm n a u sym i j]; exact off j i jl il (by omega)) (by
    intro i _; rw [sum_const,List.length_range]; grind)
  have pos := sum_mono (List.range n) (fun i hi => Int.mul_le_mul_of_nonneg_right (diagonal i (List.mem_range.mp hi))
    (show 0 ≤ y i*y i by by_cases h : 0 ≤ y i; exact Int.mul_nonneg h h; exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)))
  have entry (i j : Nat) : y i*g i j*y j = y i*r i j*y j + (if i=j then g i i*(y i*y i) else 0) := by
    by_cases h : i=j <;> simp [h,r] <;> grind
  change 0 ≤ form (List.range n) g y
  unfold form; simp only [entry,sum_add,point_mass _ _ _ List.nodup_range]
  have eq := total_congr (List.range n) (f := fun i => if i ∈ List.range n then g i i*(y i*y i) else 0)
    (g := fun i => g i i*(y i*y i)) (fun i hi => by simp [hi])
  rw [eq]; rw [sum_mul] at pos; unfold form at residual; rw [Int.mul_assoc 2] at residual; omega

end Folkman.Solution.Triangular
