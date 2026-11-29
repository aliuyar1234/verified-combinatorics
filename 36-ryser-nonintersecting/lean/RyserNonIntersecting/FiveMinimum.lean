import RyserNonIntersecting.Residual

namespace RyserNonIntersecting.FiveMinimum
open PartiteHypergraph

private theorem pairCover {H : PartiteHypergraph 5 m} (hi : H.IsIntersecting)
    (k : Nat) (xs : List (Fin m)) (h : xs.length ≤ 2*k) :
    ∃ s : List (Fin 5 × Nat), s.length ≤ k ∧ ∀ a ∈ xs, ∃ z ∈ s, H.edge a z.1 = z.2 := by
  induction k generalizing xs with
  | zero =>
    have nil : xs = [] := List.length_eq_zero_iff.mp (by omega)
    exact ⟨[],by simp,by simp [nil]⟩
  | succ k ih =>
    match xs with
    | [] => exact ⟨[],by simp,by simp⟩
    | [a] => exact ⟨[(0,H.edge a 0)],by simp,by simp⟩
    | a::b::rest =>
      obtain ⟨s,hs,hit⟩ := ih rest (by simp at h; omega)
      obtain ⟨p,eq⟩ := hi a b
      refine ⟨(p,H.edge a p)::s,by simp; omega,fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl|hx
      · exact ⟨_,List.mem_cons_self,rfl⟩
      rcases List.mem_cons.mp hx with rfl|hx
      · exact ⟨_,List.mem_cons_self,eq.symm⟩
      obtain ⟨z,hz,h⟩ := hit x hx
      exact ⟨z,List.mem_cons_of_mem _ hz,h⟩

private theorem smallerCover {H : PartiteHypergraph 5 m} (hi : H.IsIntersecting)
    (Q : List (Fin 5 × Nat)) (k : Nat) (cost : Q.length+k ≤ 3)
    (short : ((List.finRange m).filter (fun a => !(Q.any (fun z => H.edge a z.1 == z.2)))).length ≤ 2*k) :
    H.HasTransversalAtMost 3 := by
  obtain ⟨s,hs,hits⟩ := pairCover hi k _ short
  refine ⟨Q++s,by simp; omega,fun a => ?_⟩
  by_cases hit : ∃ z ∈ Q, H.edge a z.1 = z.2
  · obtain ⟨z,hz,he⟩ := hit
    exact ⟨z,List.mem_append_left _ hz,he⟩
  · obtain ⟨z,hz,he⟩ := hits a (by simp [List.mem_finRange]; exact fun i v h e => hit ⟨(i,v),h,e⟩)
    exact ⟨z,List.mem_append_right _ hz,he⟩

private theorem swap_sum (xs : List α) (ys : List β) (f : α → β → Nat) :
    (xs.map (fun x => (ys.map (f x)).sum)).sum = (ys.map (fun y => (xs.map (fun x => f x y)).sum)).sum := by
  have add (f g : β → Nat) (zs : List β) :
      (zs.map f).sum + (zs.map g).sum = (zs.map (fun y => f y + g y)).sum := by
    induction zs with
    | nil => rfl
    | cons y zs ih => simp only [List.map_cons,List.sum_cons]; omega
  induction xs with
  | nil => simp [List.map_const',List.sum_replicate_nat]
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    exact add _ _ _

private theorem sum_le (xs : List α) (w : α → Nat) (b : Nat) (h : ∀ a, w a ≤ b) :
    (xs.map w).sum ≤ xs.length*b := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [Nat.succ_mul]; have := h x; omega

private theorem sum_ge (xs : List α) (w : α → Nat) (b : Nat) (h : ∀ a, b ≤ w a) :
    xs.length*b ≤ (xs.map w).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [Nat.succ_mul]; have := h x; omega

private theorem eightCover (H : PartiteHypergraph 5 8) (hi : H.IsIntersecting) :
    H.HasTransversalAtMost 3 := by
  apply Classical.byContradiction
  intro no
  let R := List.finRange 8
  let P := List.finRange 5
  let n (p : Fin 5) (v : Nat) := R.countP (fun a => H.edge a p == v)
  have unique (p v) : n p v ≤ 3 := by
    apply Classical.byContradiction
    intro h
    apply no (smallerCover hi [(p,v)] 2 (by simp) ?_)
    have count := List.length_eq_countP_add_countP (fun a => H.edge a p == v) (l := R)
    change ¬R.countP _ ≤ 3 at h
    change 8 = _ + _ at count
    simp [List.countP_eq_length_filter,R,Bool.beq_eq_decide_eq] at count h ⊢
    omega
  have two (p u v) (ne : u ≠ v) : n p u + n p v ≤ 5 := by
    apply Classical.byContradiction
    intro h
    apply no (smallerCover hi [(p,u),(p,v)] 1 (by simp) ?_)
    have partition (xs : List (Fin 8)) :
        xs.countP (fun a => H.edge a p == u) + xs.countP (fun a => H.edge a p == v) +
          (xs.filter fun a => !(H.edge a p == u || H.edge a p == v)).length = xs.length := by
      induction xs with
      | nil => simp
      | cons x xs ih =>
        by_cases hx : H.edge x p = u <;> by_cases hy : H.edge x p = v <;> simp_all <;> omega
    have count := partition R
    change ¬ R.countP _ + R.countP _ ≤ 5 at h
    simp [R] at h count ⊢
    omega
  have upper (p : Fin 5) : (R.map (fun a => n p (H.edge a p))).sum ≤ 19 := by
    by_cases big : ∃ v, n p v = 3
    · obtain ⟨v,hv⟩ := big
      have estimate (xs : List (Fin 8)) : (xs.map (fun a => n p (H.edge a p))).sum ≤
          2*xs.length + xs.countP (fun a => H.edge a p == v) := by
        induction xs with
        | nil => simp
        | cons x xs ih =>
          by_cases eq : H.edge x p = v
          · simp [eq,hv]; omega
          · have b := two p (H.edge x p) v eq
            simp [eq]; omega
      have q := estimate R
      change R.countP _ = 3 at hv
      simp [R] at q hv ⊢
      omega
    · have bound (a : Fin 8) : n p (H.edge a p) ≤ 2 := by
        have := unique p (H.edge a p)
        have ne : n p (H.edge a p) ≠ 3 := fun eq => big ⟨_,eq⟩
        omega
      have q := sum_le R _ 2 bound
      simp [R] at q ⊢
      omega
  have lower (a : Fin 8) : 12 ≤ (P.map (fun p => n p (H.edge a p))).sum := by
    let other (p : Fin 5) := (R.erase a).filter (fun x => H.edge x p == H.edge a p)
    have decomp (p) : n p (H.edge a p) = (other p).length + 1 := by
      have perm := List.perm_cons_erase (List.mem_finRange a)
      have count := perm.countP_eq (fun x => H.edge x p == H.edge a p)
      simpa [n,other,R,List.countP_eq_length_filter] using count
    have sub : R.erase a ⊆ P.flatMap other := by
      intro x hx
      obtain ⟨p,hp⟩ := hi x a
      exact List.mem_flatMap.mpr ⟨p,List.mem_finRange _,List.mem_filter.mpr ⟨hx,by simpa using hp⟩⟩
    have cnt := ((List.nodup_finRange 8).erase a).length_le_of_subset sub
    have erase : (R.erase a).length = 7 := by simp [R,List.length_erase_of_mem (List.mem_finRange a)]
    have total (xs : List (Fin 5)) : (xs.map (fun p => n p (H.edge a p))).sum =
        (xs.flatMap other).length + xs.length := by
      induction xs with
      | nil => simp
      | cons p xs ih =>
        simp only [List.map_cons,List.sum_cons,List.flatMap_cons,List.length_append,List.length_cons,ih]
        rw [decomp p]; omega
    have t := total P
    rw [erase] at cnt
    change _ = _ + (List.finRange 5).length at t
    simp only [List.length_finRange] at t
    omega
  have lo := sum_ge R _ 12 lower
  have up := sum_le P _ 19 upper
  have sw := swap_sum R P (fun a p => n p (H.edge a p))
  simp only [R,P,List.length_finRange] at lo up sw
  omega

/-- Every intersecting five-partite family with at most eight rows has a three-cover. -/
theorem small_intersecting {H : PartiteHypergraph 5 m} (hi : H.IsIntersecting) (size : m ≤ 8) :
    H.HasTransversalAtMost 3 := by
  cases m with
  | zero => exact ⟨[],by simp,fun i => Fin.elim0 i⟩
  | succ n =>
    let pick (i : Fin 8) : Fin (n+1) := ⟨min i.val n,by omega⟩
    let G : PartiteHypergraph 5 8 := ⟨fun i => H.edge (pick i)⟩
    obtain ⟨s,hs,hit⟩ := eightCover G (fun i j => hi (pick i) (pick j))
    refine ⟨s,hs,fun a => ?_⟩
    let i : Fin 8 := ⟨a.val,by omega⟩
    have eq : pick i = a := Fin.ext (by simp [pick,i]; omega)
    obtain ⟨z,hz,he⟩ := hit i
    exact ⟨z,hz,by simpa [G,eq] using he⟩

theorem residual_size {H : PartiteHypergraph 5 m} (hm : H.MatchingAtMost 2)
    (no : ¬H.HasTransversalAtMost 8) (e : Fin m) : 9 ≤ (H.disjointRows e).length := by
  apply Classical.byContradiction
  intro small
  exact no (lift_residual_cover (small_intersecting (intersecting_of_one (residual_matching hm e)) (by omega)))

end RyserNonIntersecting.FiveMinimum
