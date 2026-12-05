import Folkman.OrbitMatrix

namespace Folkman.Solution.OrbitMatrix
open Gram Triangular PackedLanes PackedPositive

abbrev Raw := Shift → Nat → Int

def packedGroup (n : Nat) (cls : Nat → Nat) (raw : Raw) (g : Nat) :=
  total (List.range n) fun k => if cls k=g then total shifts (fun s => raw s k) else 0

def packedProduct (r : Rows) (c : Int) (raw : Raw) (sum : Int) (i : Nat) (d : Shift) :=
  total (r i) (fun t => t.weight*raw (difference t.offset d) t.target) + c*sum

theorem pack_product (n w : Nat) (r : Rows) (cls : Nat → Nat) (c : Int) (v : Values) (raw : Raw)
    (hi : ∀ i < n, ∀ t ∈ r i, t.target<n)
    (factors : ∀ d i, i<n → pack (2^w : Nat) n (v d i) = raw d i) (i : Nat) (il : i<n) (d : Shift) :
    pack (2^w : Nat) n (product n r cls c v i d) = packedProduct r c raw (packedGroup n cls raw (cls i)) i d := by
  unfold product packedProduct; rw [pack_add,pack_mul,SparseCertificate.pack_total]; congr 1
  · apply total_congr; intro t ht; rw [pack_mul,factors _ _ (hi i il t ht)]
  · congr 1; unfold groupSum packedGroup; rw [SparseCertificate.pack_total]; apply total_congr
    intro k hk; by_cases eq : cls k=cls i
    · simp only [eq,↓reduceIte,SparseCertificate.pack_total]; apply total_congr; intro s _; exact factors _ _ (List.mem_range.mp hk)
    · simp only [eq,↓reduceIte,pack_zero]

def localForm (piv : Nat → Shift → Int) (i : Nat) (y : Shift → Int) :=
  form shifts (fun r s => piv i (difference r s)) y

private theorem class_orthogonal (n : Nat) (a u : Nat → Nat → Int) (d : Int) (piv : Nat → Shift → Int)
    (hp : ∀ i<n, ∀ r s, action (13*n) a u (index i r) (index i s) = piv i (difference r s)) (y : Nat → Int) :
    form (List.range (13*n)) (pivotBlock (13*n) a u orbit d) y =
      d*total (List.range n) (fun i => localForm piv i (fun r => y (index i r))) := by
  unfold form; rw [sum_indices,← sum_mul]; apply total_congr; intro i hi
  have il := List.mem_range.mp hi
  unfold localForm form; rw [← sum_mul]; apply total_congr; intro r _
  rw [sum_indices]
  have column (k : Nat) : total shifts (fun s => y (index i r)*pivotBlock (13*n) a u orbit d (index i r) (index k s)*y (index k s)) =
      if i=k then d*total shifts (fun s => y (index i r)*piv i (difference r s)*y (index i s)) else 0 := by
    unfold pivotBlock; simp only [orbit_index]; by_cases eq : i=k
    · subst k; simp only [↓reduceIte,hp _ il]; rw [← sum_mul]; apply total_congr; intro s _; grind
    · simp [eq,sum_const]
  simp only [column,point_mass _ _ _ List.nodup_range,hi,↓reduceIte]

/-- Integer checks in the group ring of the thirteen rotations suffice for the
physical form. All quantities in the conclusion refer to actual edge positions. -/
theorem positive (n : Nat) (r : Rows) (cls : Nat → Nat) (c : Int) (v : Values)
    (d b e μ : Int) (hd : 0 < d) (hb : 0 ≤ b) (he : 0 ≤ e)
    (sym : ∀ i < 13*n, ∀ j < 13*n, matrix r cls c i j = matrix r cls c j i)
    (target : ∀ i<n, ∀ t ∈ r i, t.target<n)
    (fac : ∀ s i, i<n → (v s i i = if s=0 then d else 0) ∧
      (∀ j<i, v s i j = 0) ∧ ∀ j<n, -b ≤ v s i j ∧ v s i j ≤ b)
    (off : ∀ i<n, ∀ s j, j<n → i<j → -e ≤ product n r cls c v i s j ∧ product n r cls c v i s j ≤ e)
    (piv : Nat → Shift → Int) (diag : ∀ i<n, ∀ s, product n r cls c v i s i = piv i s)
    (lower : ∀ i<n, ∀ y, μ*total shifts (fun s => y s*y s) ≤ localForm piv i y)
    (budget : (13*n : Nat)*((13*n : Nat)*(b*e)) ≤ d*μ) (x : Nat → Int) :
    0 ≤ form (List.range (13*n)) (matrix r cls c) x := by
  let N := 13*n
  let u := lift v
  have ol (i : Nat) (hi : i < N) : orbit i < n := by dsimp [orbit,N] at *; omega
  have same (i j : Nat) (eq : orbit i=orbit j) (ne : i≠j) : difference (phase i) (phase j) ≠ 0 := by
    have := index_decode i; have := index_decode j
    intro h; have p := congrArg Fin.val h
    dsimp [difference,phase,orbit,index] at *; omega
  have lowerTri (i j : Nat) (hi : i<N) (hj : j<N) (ho : orbit j ≤ orbit i) (ne : i≠j) : u i j = 0 := by
    have h := fac (difference (phase i) (phase j)) (orbit i) (ol i hi)
    by_cases eq : orbit i=orbit j
    · unfold u lift; rw [← eq,h.1]; simp [same i j eq ne]
    · exact h.2.1 _ (by omega)
  have product_eq (i j : Nat) (hi : i<N) : action N (matrix r cls c) u i j =
      product n r cls c v (orbit i) (difference (phase i) (phase j)) (orbit j) := by
    have h := action_eq n r cls c v (orbit i) (orbit j) (phase i) (phase j) (target _ (ol i hi))
    simpa only [index_decode] using h
  apply block_positive N (matrix r cls c) u orbit d b e hd hb he sym
  · intro i hi; unfold u lift; rw [diff_self,(fac _ _ (ol i hi)).1]; rfl
  · intro i hi j hj; apply lowerTri _ _ hi (by omega) _ (by omega); dsimp [orbit]; omega
  · exact fun k hk i hi => lowerTri k i hk hi
  · intro i hi j hj; exact (fac _ _ (ol i hi)).2.2 _ (ol j hj)
  · intro i hi j hj ij; rw [product_eq _ _ hi]; exact off _ (ol i hi) _ _ (ol j hj) ij
  · intro y
    rw [class_orthogonal n _ _ _ piv (fun i il a b =>
      (action_eq n r cls c v i i a b (target i il)).trans (diag _ il _)) y,sum_indices]
    have h := sum_mono (List.range n) (fun i hi => lower i (List.mem_range.mp hi) (fun s => y (index i s)))
    rw [sum_mul] at h
    let norm := total (List.range n) fun i => total shifts (fun s => y (index i s)*y (index i s))
    have nn : 0 ≤ norm := sum_nonneg _ (fun i _ => sum_nonneg _ (fun s _ => by
      by_cases h : 0 ≤ y (index i s)
      · exact Int.mul_nonneg h h
      · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)))
    have q := Int.mul_le_mul_of_nonneg_right budget nn
    have scale := Int.mul_le_mul_of_nonneg_left h (Int.le_of_lt hd)
    rw [Int.mul_assoc d μ] at q
    exact Int.le_trans q scale

end Folkman.Solution.OrbitMatrix
