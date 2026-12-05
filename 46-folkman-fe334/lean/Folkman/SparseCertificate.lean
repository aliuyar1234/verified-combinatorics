import Folkman.PackedPositive

namespace Folkman.Solution.SparseCertificate
open Gram PackedLanes PackedPositive Triangular

abbrev Row := List (Nat × Int)

def coeff (r : Row) (j : Nat) : Int := total r fun t => if t.1 = j then t.2 else 0

def applyRow (r : Row) (v : Nat → Int) : Int := total r fun t => t.2*v t.1

def classTotal (n : Nat) (cls : Nat → Nat) (v : Nat → Int) (g : Nat) :=
  total (List.range n) fun k => if cls k = g then v k else 0

def matrix (r : Nat → Row) (cls : Nat → Nat) (c : Int) (i j : Nat) :=
  coeff (r i) j + (if cls i=cls j then c else 0)

private theorem coeff_zero {r : Row} {j : Nat} (h : ∀ t ∈ r, t.1 ≠ j) : coeff r j = 0 := by
  rw [coeff,total_congr r (g := fun _ => 0) (fun t ht => by simp [h t ht]),sum_const,Int.mul_zero]

theorem matrix_symm (n : Nat) (r : Nat → Row) (cls : Nat → Nat) (c : Int)
    (s : ∀ i < n, ∀ t ∈ r i, coeff (r i) t.1 = coeff (r t.1) i) :
    ∀ i < n, ∀ j < n, matrix r cls c i j = matrix r cls c j i := by
  intro i hi j hj
  have eq : coeff (r i) j = coeff (r j) i := by
    by_cases h : ∃ t ∈ r i, t.1=j
    · obtain ⟨t,ht,rfl⟩ := h; exact s i hi t ht
    · by_cases k : ∃ t ∈ r j, t.1=i
      · obtain ⟨t,ht,rfl⟩ := k; exact (s j hj t ht).symm
      · rw [coeff_zero (fun t ht eq => h ⟨t,ht,eq⟩), coeff_zero (fun t ht eq => k ⟨t,ht,eq⟩)]
  simp only [matrix,eq]; by_cases h : cls i=cls j <;> simp [h, Ne.symm]

private theorem apply_eq (n : Nat) (r : Row) (v : Nat → Int) (h : ∀ t ∈ r, t.1 < n) :
    total (List.range n) (fun j => coeff r j*v j) = applyRow r v := by
  have prod (i : Nat) : coeff r i*v i = total r (fun t => if t.1=i then t.2*v t.1 else 0) := by
    rw [Int.mul_comm,coeff,← sum_mul]; apply total_congr; intro t _
    by_cases e : t.1=i <;> simp [e,Int.mul_comm]
  simp only [prod]; rw [sum_swap]; unfold applyRow; apply total_congr; intro t ht
  rw [point_mass _ t.1 _ List.nodup_range]; simp [h t ht]

theorem apply_matrix (n : Nat) (r : Nat → Row) (cls : Nat → Nat) (c : Int) (v : Nat → Int)
    (i : Nat) (h : ∀ t ∈ r i, t.1 < n) :
    total (List.range n) (fun j => matrix r cls c i j * v j) =
      applyRow (r i) v + c*classTotal n cls v (cls i) := by
  have point (j : Nat) : matrix r cls c i j * v j =
      coeff (r i) j*v j + c*(if cls j=cls i then v j else 0) := by
    by_cases e : cls i=cls j <;> simp [matrix,e,Ne.symm,Int.add_mul]
  simp only [point,sum_add,sum_mul,apply_eq n _ _ h,classTotal]

theorem pack_total (b : Int) (n : Nat) (s : List α) (f : α → Nat → Int) :
    pack b n (fun j => total s (fun k => f k j)) = total s (fun k => pack b n (f k)) := by
  induction s with
  | nil => exact pack_zero b n
  | cons k ks ih =>
    change pack b n (fun j => f k j+total ks (fun a => f a j)) = pack b n (f k)+_
    change pack b n (fun j => f k j+total ks (fun a => f a j)) = pack b n (f k)+total ks (fun a => pack b n (f a))
    rw [pack_add,ih]

theorem pack_action (n w : Nat) (a u : Nat → Nat → Int) (i : Nat) (raw : Nat → Int)
    (h : ∀ k < n, pack (2^w : Nat) n (u k) = raw k) :
    pack (2^w : Nat) n (Triangular.action n a u i) = total (List.range n) (fun k => a i k * raw k) := by
  unfold Triangular.action; rw [pack_total]; apply total_congr; intro k hk
  rw [pack_mul,h k (List.mem_range.mp hk)]

/-- The input rows give a sparse symmetric matrix plus one constant correction
for each class. Each row proof checks its factor digits and its packed product. -/
theorem positive (n w bias d : Nat) (e p c limit : Int)
    (r : Nat → Row) (cls : Nat → Nat) (raw sums : Nat → Int)
    (hw : 1 < 2^w) (hh : 2^(w-1) < 2^w) (hb : 0 < bias) (hd : 0 < d)
    (he : 0 ≤ e) (hlim : 2*bias ≤ 2^w)
    (rows : ∀ i < n, ∀ t ∈ r i, t.1 < n)
    (sym : ∀ i < n, ∀ t ∈ r i, coeff (r i) t.1 = coeff (r t.1) i)
    (entries : ∀ i < n, ∀ j < n, -limit ≤ matrix r cls c i j ∧ matrix r cls c i j ≤ limit)
    (size : 0 ≤ limit ∧ (n : Int)*(limit*bias)+e < (2^(w-1) : Nat) ∧
      (n : Int)*(limit*bias)+e+(2^(w-1) : Nat) < (2^w : Nat))
    (sums_ok : ∀ i < n, sums (cls i) = classTotal n cls raw (cls i))
    (factors : ∀ i < n, factorOK w n bias d i (raw i) = true)
    (products : ∀ i < n, rowOK w n i (applyRow (r i) raw + c*sums (cls i)) e p = true)
    (budget : (n+1 : Int)*(n*bias*e) ≤ d*p) (x : Nat → Int) : 0 ≤ form (List.range n) (matrix r cls c) x := by
  let u := fun i => value w n bias (raw i)
  have fac i hi := factor_sound w n bias d i (raw i) hw hb hlim (factors i hi)
  have full i (hi : i < n) := row_sound w n i (Triangular.action n (matrix r cls c) u i)
    (applyRow (r i) raw+c*sums (cls i)) e p hw hh he hi (by
      rw [pack_action n w _ _ i raw (fun k hk => (fac k hk).1),apply_matrix _ _ _ _ _ _ (rows i hi),sums_ok i hi]) (by
      intro j hj; have h := abs_total (List.range n) (fun k => matrix r cls c i k*u k j) (limit*bias) (by
        intro k hk; exact abs_prod size.1 (by omega) (entries i hi k (List.mem_range.mp hk)) ((fac k (List.mem_range.mp hk)).2.2.2 j hj))
      rw [List.length_range] at h; unfold Triangular.action; dsimp only; omega) (products i hi)
  apply sparse_positive n _ u d bias e p (by omega) (by omega) he (matrix_symm n r cls c sym)
    (fun i hi => (fac i hi).2.1) (fun i hi => (fac i hi).2.2.1)
    (fun i hi => (fac i hi).2.2.2) (fun i hi => (full i hi).2) (fun i hi => (full i hi).1) budget x

end Folkman.Solution.SparseCertificate
