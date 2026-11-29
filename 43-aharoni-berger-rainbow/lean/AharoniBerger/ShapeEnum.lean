import AharoniBerger.Left

namespace AharoniBerger.Left

/-- If an available color is required less often than another, some remaining
vertex must take the second color without taking the first. -/
private def feasible {n} (allowed : List Nat) (d : Fin n → Nat) : Bool :=
  (List.finRange n).all fun i =>
    (d i == 0 || allowed.any (fun x => x.testBit i.val)) &&
    (List.finRange n).all fun j =>
      d i ≤ d j || allowed.any (fun x => x.testBit i.val && !x.testBit j.val)

private theorem feasible_of_shape {n} {s allowed : List Nat} {d : Fin n → Nat}
    (hm : s ⊆ allowed) (hd : ∀ c, s.countP (fun x => x.testBit c.val) = d c) :
    feasible allowed d := by
  simp only [feasible, List.all_eq_true, List.mem_finRange, forall_const, Bool.and_eq_true,
    Bool.or_eq_true, beq_iff_eq, List.any_eq_true, decide_eq_true_eq]
  intro i
  constructor
  · by_cases h : d i = 0
    · exact .inl h
    · right
      have h' : 0 < s.countP (fun x => x.testBit i.val) := by rw [hd]; omega
      obtain ⟨x,hx,hxi⟩ := List.countP_pos_iff.mp h'
      exact ⟨x,hm hx,hxi⟩
  · intro j
    by_cases h : d i ≤ d j
    · exact .inl h
    · right
      apply Classical.byContradiction
      intro hno
      apply h
      rw [← hd i, ← hd j]
      apply List.countP_mono_left
      intro x hx hi
      apply Classical.byContradiction
      intro hj
      exact hno ⟨x, hm hx, by simp [hi, hj]⟩

/-- Extend an incidence pattern by taking or skipping the least available mask.
Taking a mask excludes every remaining disjoint mask. The budget is the remaining
number of left vertices required by each color. -/
def enumerateShapes {n : Nat} (fuel : Nat) (allowed : List Nat) (d : Fin n → Nat) :
    List (List Nat) :=
  match fuel, allowed with
  | 0, _ | _, [] => if ∀ c, d c = 0 then [[]] else []
  | fuel+1, x::xs =>
    if !feasible (x::xs) d then [] else
    enumerateShapes fuel xs d ++
    (if ∀ c, x.testBit c.val → 0 < d c then
      (enumerateShapes fuel (x :: xs.filter (fun y => x &&& y != 0))
        (fun c => d c - (if x.testBit c.val then 1 else 0))).map (x :: ·)
    else [])

theorem enumerateShapes_complete {n fuel : Nat} (allowed s : List Nat) (d : Fin n → Nat)
    (hf : s.length + allowed.length ≤ fuel) (hs : s.Pairwise (· ≤ ·))
    (ha : allowed.Pairwise (· ≤ ·)) (hm : s ⊆ allowed)
    (hi : s.Pairwise (fun x y => x &&& y ≠ 0))
    (hd : ∀ c, s.countP (fun x => x.testBit c.val) = d c) :
    s ∈ enumerateShapes fuel allowed d := by
  induction fuel generalizing allowed d s with
  | zero =>
    have he : s = [] := List.length_eq_zero_iff.mp (by omega)
    subst s
    have h c := hd c
    simp at h
    simp [enumerateShapes, fun c => (h c).symm]
  | succ fuel ih =>
    cases allowed with
    | nil =>
      have he : s = [] := by simpa using hm
      subst s
      simp at hd
      simp [enumerateShapes, fun c => (hd c).symm]
    | cons x xs =>
      have hfes := feasible_of_shape hm hd
      simp only [enumerateShapes, hfes, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.mem_append]
      have ha' := List.pairwise_cons.mp ha
      simp only [List.length_cons] at hf
      by_cases hx : x ∈ s
      · right
        obtain ⟨a,t,rfl⟩ := List.exists_cons_of_ne_nil (l := s) (fun h => by simp [h] at hx)
        have hax : a=x := by
          have ha₁ := hm (List.mem_cons_self (a:=a))
          rcases List.mem_cons.mp hx with h|h
          · exact h.symm
          · have hale := (List.pairwise_cons.mp hs).1 x h
            rcases List.mem_cons.mp ha₁ with h|h
            · exact h
            · exact Nat.le_antisymm hale (ha'.1 _ h)
        subst a
        have hbudget c := hd c
        simp only [List.countP_cons] at hbudget
        have hpos : ∀ c, x.testBit c.val → 0 < d c := by
          intro c hc
          have h := hbudget c
          simp [hc] at h
          omega
        rw [ite_eq_left hpos, List.mem_map]
        refine ⟨t, ?_, rfl⟩
        apply ih
        · have := List.length_filter_le (fun y => x &&& y != 0) xs
          simp only [List.length_cons] at *
          omega
        · exact (List.pairwise_cons.mp hs).2
        · exact List.pairwise_cons.mpr ⟨fun y hy => ha'.1 _ (List.mem_filter.mp hy).1,
            ha'.2.filter _⟩
        · intro y hy
          rcases List.mem_cons.mp (hm (List.mem_cons_of_mem _ hy)) with h|h
          · exact List.mem_cons.mpr (.inl h)
          · exact List.mem_cons.mpr (.inr (List.mem_filter.mpr ⟨h, by
                simpa using (List.pairwise_cons.mp hi).1 y hy⟩))
        · exact (List.pairwise_cons.mp hi).2
        · intro c
          have h := hbudget c
          by_cases hc : x.testBit c.val <;> simp [hc] at h ⊢ <;> omega
      · left
        apply ih xs s d (by omega) hs ha'.2 _ hi hd
        intro y hy
        rcases List.mem_cons.mp (hm hy) with h|h
        · exact False.elim (hx (h ▸ hy))
        · exact h

private theorem generate_end {n : Nat} (d : Fin n → Nat) (s : List Nat)
    (h : s ∈ (if ∀ c, d c = 0 then [[]] else [])) :
    s = [] ∧ ∀ c, d c = 0 := by
  split at h <;> simp_all

theorem enumerateShapes_sound {n fuel : Nat} (allowed s : List Nat) (d : Fin n → Nat)
    (ha : allowed.Pairwise (· ≤ ·)) (hb : ∀ x ∈ allowed, 0 < x)
    (hm : s ∈ enumerateShapes fuel allowed d) :
    s ⊆ allowed ∧ s.Pairwise (· ≤ ·) ∧ s.Pairwise (fun x y => x &&& y ≠ 0) ∧
      ∀ c, s.countP (fun x => x.testBit c.val) = d c := by
  induction fuel generalizing allowed d s with
  | zero =>
    obtain ⟨rfl,hd⟩ := generate_end d s hm
    simp [hd]
  | succ fuel ih =>
    cases allowed with
    | nil =>
      obtain ⟨rfl,hd⟩ := generate_end d s hm
      simp [hd]
    | cons x xs =>
      rw [enumerateShapes] at hm
      split at hm
      · simp at hm
      rcases List.mem_append.mp hm with h|h
      · obtain ⟨hsub,hs,hi,hc⟩ := ih xs s d (List.pairwise_cons.mp ha).2
          (fun y hy => hb y (List.mem_cons_of_mem _ hy)) h
        exact ⟨fun _ hy => List.mem_cons_of_mem _ (hsub hy),hs,hi,hc⟩
      · split at h
        next hpos =>
          obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h
          have hsub : x :: xs.filter (fun y => x &&& y != 0) ⊆ x :: xs := by
            intro y hy
            rcases List.mem_cons.mp hy with h|h
            · exact List.mem_cons.mpr (.inl h)
            · exact List.mem_cons_of_mem _ (List.mem_filter.mp h).1
          have ha' : (x :: xs.filter (fun y => x &&& y != 0)).Pairwise (· ≤ ·) :=
            ha.sublist (List.Sublist.cons_cons _ List.filter_sublist)
          obtain ⟨htsub,hts,hti,htc⟩ := ih _ t _ ha' (fun y hy => hb y (hsub hy)) ht
          refine ⟨?_, List.pairwise_cons.mpr ⟨?_,hts⟩, List.pairwise_cons.mpr ⟨?_,hti⟩, ?_⟩
          · intro y hy
            rcases List.mem_cons.mp hy with h|h
            · exact List.mem_cons.mpr (.inl h)
            · exact hsub (htsub h)
          · intro y hy
            rcases List.mem_cons.mp (hsub (htsub hy)) with h|h
            · omega
            · exact (List.pairwise_cons.mp ha).1 _ h
          · intro y hy
            rcases List.mem_cons.mp (htsub hy) with h|h
            · subst y; simpa using Nat.ne_of_gt (hb x List.mem_cons_self)
            · simpa using (List.mem_filter.mp h).2
          · intro c
            rw [List.countP_cons,htc c]
            by_cases h : x.testBit c.val
            · have := hpos c h
              simp [h]; omega
            · simp [h]
        next => simp at h

private theorem sum_map_plus {α} (cs : List α) (f g : α → Nat) :
    (cs.map (fun c => f c + g c)).sum = (cs.map f).sum + (cs.map g).sum := by
  induction cs with
  | nil => rfl
  | cons a cs ih => simp only [List.map_cons, List.sum_cons, ih]; omega

private theorem incidenceBound (s cs : List Nat) (h : ∀ x ∈ s, ∃ c ∈ cs, x.testBit c) :
    s.length ≤ (cs.map (fun c => s.countP (fun x => x.testBit c))).sum := by
  induction s with
  | nil => simp
  | cons x s ih =>
    obtain ⟨c,hc,hbit⟩ := h x (by simp)
    have h' := ih (fun y hy => h y (by simp [hy]))
    have pos : 0 < (cs.map (fun j => if x.testBit j then 1 else 0)).sum := by
      apply List.sum_pos_iff_exists_pos_nat.mpr
      exact ⟨1, List.mem_map.mpr ⟨c,hc,by simp [hbit]⟩, Nat.zero_lt_one⟩
    simp only [List.length_cons,List.countP_cons,sum_map_plus]
    omega

/-- Finite left-support test with no bound on the right vertex set. -/
def supportPatterns (n m : Nat) : List (List Nat) :=
  enumerateShapes (n*m + (2^n-1)) (List.range' 1 (2^n-1)) (fun _ : Fin n => m)

theorem mem_supportPatterns {n m : Nat} {s : List Nat} (hs : s.Pairwise (· ≤ ·))
    (hb : ∀ x ∈ s, 0 < x ∧ x < 2^n) (hi : s.Pairwise (fun x y => x &&& y ≠ 0))
    (hc : ∀ c : Fin n, s.countP (fun x => x.testBit c.val) = m) :
    s ∈ supportPatterns n m := by
  apply enumerateShapes_complete _ s _ _ hs List.pairwise_le_range' _ hi hc
  · have fuel := incidenceBound s (List.range n) (by
      intro x hx
      obtain ⟨hx₁,hx₂⟩ := hb x hx
      obtain ⟨i,hi⟩ := Nat.exists_testBit_of_ne_zero (Nat.ne_of_gt hx₁)
      refine ⟨i, List.mem_range.mpr ?_, hi⟩
      apply Classical.byContradiction
      intro h
      have := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_gt h)
      have := Nat.testBit_lt_two_pow (i := i) (Nat.lt_of_lt_of_le hx₂ this)
      simp_all)
    have he : ((List.range n).map (fun c => s.countP (fun x => x.testBit c))) =
        List.replicate n m := by
      apply List.eq_replicate_iff.mpr
      exact ⟨by simp, by
        intro v hv
        obtain ⟨i,him,rfl⟩ := List.mem_map.mp hv
        exact hc ⟨i,List.mem_range.mp him⟩⟩
    rw [he,List.sum_replicate_nat] at fuel
    simp only [List.length_range']
    omega
  · intro x hx
    have := hb x hx
    rw [List.mem_range'_1]
    omega

theorem mem_supportPatterns_iff {n m : Nat} {s : List Nat} :
    s ∈ supportPatterns n m ↔ s.Pairwise (· ≤ ·) ∧ (∀ x ∈ s, 0 < x ∧ x < 2^n) ∧
      s.Pairwise (fun x y => x &&& y ≠ 0) ∧
      ∀ c : Fin n, s.countP (fun x => x.testBit c.val) = m := by
  constructor
  · intro h
    obtain ⟨hsub,hs,hi,hc⟩ := enumerateShapes_sound _ _ _ List.pairwise_le_range'
      (fun _ hx => (List.mem_range'_1.mp hx).1) h
    exact ⟨hs,fun x hx => by have := List.mem_range'_1.mp (hsub hx); omega,hi,hc⟩
  · rintro ⟨hs,hb,hi,hc⟩
    exact mem_supportPatterns hs hb hi hc

theorem of_supportPatterns {n m : Nat} (hn : 0 < n) (hm : 0 < m)
    (allGood : ∀ s ∈ supportPatterns n m, ShapeGood n m s) : AharoniBergerAt n m :=
  of_shapeGood hn hm (fun s hs hb hi hc => allGood s (mem_supportPatterns hs hb hi hc))

end AharoniBerger.Left
