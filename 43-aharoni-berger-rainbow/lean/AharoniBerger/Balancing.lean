import Std

namespace AharoniBerger.Balancing

private def potential (d : Int) (r : Nat) : Int := d^4 + 6*d^2*r + 3*(r : Int)^2

private theorem split_potential (d : Int) (r : Nat) :
    potential (d+1) r + potential (d-1) r ≤ 2 * potential d (r+1) := by
  simp only [potential, Int.natCast_add, Int.cast_ofNat_Int]
  grind

private def sign (b : Bool) : Int := if b then 1 else -1

private def imbalance (f : α → Bool) (xs : List α) : Int :=
  2 * ((xs.filter f).length : Int) - xs.length

private theorem imbalance_cons (f : α → Bool) (x : α) (xs : List α) :
    imbalance f (x::xs) = sign (f x) + imbalance f xs := by
  cases he : f x <;> simp [imbalance, sign, he] <;> omega

private theorem imbalance_ext {xs : List α} {f g : α → Bool}
    (h : ∀ x ∈ xs, f x = g x) : imbalance f xs = imbalance g xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [imbalance_cons, imbalance_cons, h x (by simp), ih (fun y hy => h y (by simp [hy]))]

private theorem restore (f : Fin V → Bool) (x : Fin V) (s : Bool)
    (xs : List (Fin V)) (nd : xs.Nodup) :
    imbalance (fun y => if y = x then s else f y) xs =
      (if x ∈ xs then sign s else 0) + imbalance f (xs.erase x) := by
  induction xs with
  | nil => simp [imbalance]
  | cons a xs ih =>
    have hn := List.nodup_cons.mp nd
    by_cases h : a = x
    · subst a
      simp only [imbalance_cons, List.mem_cons, true_or, List.erase_cons_head]
      rw [imbalance_ext (f := fun y => if y = x then s else f y) (g := f)
        (fun z hz => by
          have ne : z ≠ x := fun eq => hn.1 (eq ▸ hz)
          simp [ne])]
      simp
    · rw [imbalance_cons, ite_eq_right h, List.erase_cons_tail (by simpa using h), imbalance_cons, ih hn.2]
      simp only [List.mem_cons, Ne.symm h, false_or]
      omega

private def total (colors : List α) (f : α → Int) : Int := (colors.map f).sum

private theorem total_avg (colors : List α) (p q r : α → Int) (h : ∀ c, p c + q c ≤ 2 * r c) :
    total colors p + total colors q ≤ 2 * total colors r := by
  induction colors with
  | nil => simp [total]
  | cons c cs ih =>
    simp only [total, List.map_cons, List.sum_cons] at ih ⊢
    have := h c
    omega

private theorem finish {n V : Nat} (vertices : List (Fin V)) (rows : Fin n → List (Fin V))
    (z : Fin n → Int) (nd : ∀ c, (rows c).Nodup) (sub : ∀ c, rows c ⊆ vertices) :
    ∃ f : Fin V → Bool,
      total (List.finRange n) (fun c => (z c + imbalance f (rows c))^4) ≤
      total (List.finRange n) (fun c => potential (z c) (rows c).length) := by
  classical
  induction vertices generalizing rows z with
  | nil =>
    have empty (c : Fin n) : rows c = [] := List.eq_nil_iff_forall_not_mem.mpr (fun x hx => by
      have := sub c hx
      simp at this)
    exact ⟨fun _ => false, by simp [empty, imbalance, potential]⟩
  | cons x vs ih =>
    let rows' (c : Fin n) := (rows c).erase x
    let bump (s : Bool) (c : Fin n) := z c + if x ∈ rows c then sign s else 0
    let cost (s : Bool) := total (List.finRange n) (fun c => potential (bump s c) (rows' c).length)
    let start := total (List.finRange n) (fun c => potential (z c) (rows c).length)
    have avg : cost true + cost false ≤ 2*start := by
      apply total_avg
      intro c
      by_cases hit : x ∈ rows c
      · have he : (rows c).length = (rows' c).length + 1 := by
          have hh := List.length_erase_of_mem hit
          have tiny := List.length_pos_of_mem hit
          dsimp [rows']
          omega
        simp only [bump, hit, ite_true, sign, Bool.false_eq_true, ite_false]
        rw [he]
        exact split_potential _ _
      · simp [bump, rows', hit, List.erase_of_not_mem hit, Int.two_mul]
    obtain ⟨s,hs⟩ : ∃ s, cost s ≤ start := by
      by_cases h : cost true ≤ start
      · exact ⟨true,h⟩
      · exact ⟨false,by omega⟩
    have sub' (c : Fin n) : rows' c ⊆ vs := by
      intro y hy
      obtain ⟨hne,hm⟩ := (nd c).mem_erase_iff.mp hy
      exact (List.mem_cons.mp (sub c hm)).resolve_left hne
    obtain ⟨f,hf⟩ := ih rows' (bump s) (fun c => List.Nodup.erase x (nd c)) sub'
    refine ⟨fun y => if y = x then s else f y, ?_⟩
    have eq (c : Fin n) : z c + imbalance (fun y => if y = x then s else f y) (rows c) =
        bump s c + imbalance f (rows' c) := by
      rw [restore f x s _ (nd c)]
      exact (Int.add_assoc ..).symm
    simp only [eq]
    exact Int.le_trans hf hs


private theorem total_upper (xs : List α) (g : α → Int) (B : Int) (h : ∀ i, g i ≤ B) :
    total xs g ≤ xs.length * B := by
  induction xs with
  | nil => simp [total]
  | cons c cs ih =>
    simp only [total,List.map_cons,List.sum_cons,List.length_cons,Int.natCast_add,
      Int.cast_ofNat_Int,Int.add_mul,Int.one_mul] at ih ⊢
    have := h c
    omega

private theorem total_nonneg (xs : List α) (g : α → Int) (h : ∀ i, 0 ≤ g i) : 0 ≤ total xs g := by
  induction xs with
  | nil => simp [total]
  | cons c cs ih => exact Int.add_nonneg (h c) ih

private theorem le_total (xs : List α) (g : α → Int) (h : ∀ i, 0 ≤ g i) (hc : c ∈ xs) :
    g c ≤ total xs g := by
  induction xs with
  | nil => cases hc
  | cons i xs ih =>
    change g c ≤ g i + total xs g
    rcases List.mem_cons.mp hc with he | he
    · rw [he]
      have := total_nonneg xs g h
      omega
    · have := ih he
      have := h i
      omega

/-- A simultaneous bisection of a finite collection of vertex sets. The count
of either side in every set differs from half its size by at most e/2. -/
theorem exists_bisection {N V m e : Nat} (sets : Fin N → List (Fin V))
    (nd : ∀ c, (sets c).Nodup) (len : ∀ c, (sets c).length ≤ m)
    (bound : 3*N*m^2 < e^4) :
    ∃ f : Fin V → Bool, ∀ c, (sets c).length ≤ 2*((sets c).filter f).length + e ∧
      2*((sets c).filter f).length ≤ (sets c).length + e := by
  obtain ⟨f,hf⟩ := finish (List.finRange V) sets (fun _ => 0) nd (fun _ _ _ => List.mem_finRange _)
  simp only [Int.zero_add] at hf
  have init := total_upper (List.finRange N) (fun c => potential 0 (sets c).length) (3*(m:Int)^2)
    (fun c => by
      have h := Int.ofNat_le.mpr (Nat.pow_le_pow_left (len c) 2)
      simp only [Int.natCast_pow] at h
      simp [potential]
      omega)
  simp only [List.length_finRange] at init
  have hb := Int.ofNat_lt.mpr bound
  simp only [Int.natCast_mul,Int.natCast_pow,Int.cast_ofNat_Int] at hb
  have eq : (N:Int)*(3*(m:Int)^2) = 3*N*(m:Int)^2 := by grind
  rw [eq] at init
  refine ⟨f,fun c => ?_⟩
  let d := imbalance f (sets c)
  have positive (i : Fin N) : 0 ≤ (imbalance f (sets i))^4 := by
    rw [show 4 = 2+2 by decide,Int.pow_add]
    exact Int.mul_nonneg (Int.sq_nonneg _) (Int.sq_nonneg _)
  have hd : d^4 < (e:Int)^4 :=
    Int.lt_of_le_of_lt (le_total (List.finRange N) (fun i => (imbalance f (sets i))^4) positive (List.mem_finRange c)) (Int.lt_of_le_of_lt hf (Int.lt_of_le_of_lt init hb))
  have hpow : (d.natAbs^4 : Nat) = (d^4).natAbs := (Int.natAbs_pow d _).symm
  have ha : d.natAbs^4 ≤ e^4 := by
    apply Int.ofNat_le.mp
    rw [hpow, Int.natAbs_of_nonneg (positive c), Int.natCast_pow]
    exact Int.le_of_lt hd
  have limited := (Nat.pow_le_pow_iff_left (by decide : 4 ≠ 0)).mp ha
  have up : d ≤ d.natAbs := Int.le_natAbs
  have low : -d ≤ d.natAbs := by simpa using (Int.le_natAbs (a := -d))
  dsimp [d,imbalance] at up low limited
  omega

end AharoniBerger.Balancing
