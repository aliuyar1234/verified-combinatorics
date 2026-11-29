import AharoniBerger.Global

namespace AharoniBerger.Drisko

private abbrev Distinct {k : Nat} {α : Type} (f : Fin k → α) : Prop :=
  ∀ i j, i ≠ j → f i ≠ f j

private theorem prepend_distinct {k : Nat} {α : Type} {f : Fin k → α} {a : α}
    (hf : Distinct f) (ha : ∀ i, a ≠ f i) : Distinct (Fin.cases a f) := by
  intro i j
  induction i using Fin.cases <;> induction j using Fin.cases
  · simp
  · exact fun _ => ha _
  · exact fun _ => Ne.symm (ha _)
  · exact fun h => hf _ _ (fun e => h (congrArg Fin.succ e))

private theorem replace_distinct {k : Nat} {α : Type} {f : Fin k → α} {a : α}
    (t : Fin k) (hf : Distinct f) (ha : ∀ i, a ≠ f i) :
    Distinct (fun i => if i = t then a else f i) := by
  intro i j hij
  by_cases hi : i = t <;> by_cases hj : j = t <;> simp_all [Distinct]
  all_goals first | exact Ne.symm (ha _) | exact hf _ _ hij

variable {C m L R k : Nat}

/-- A matching with specified right endpoints. Its unvisited slots have also retained
their original left endpoints. The left vertex `x` is free in this matching. -/
private structure Track (F : MatchingFamily C m L R) (u : Fin k → Fin L)
    (v : Fin k → Fin R) (todo : List (Fin k)) (allowed : List (Fin C)) (x : Fin L) where
  col : Fin k → Fin C
  idx : Fin k → Fin m
  colors : Distinct col
  lefts : Distinct (fun i => (F.edge (col i) (idx i)).1)
  rights : ∀ i, (F.edge (col i) (idx i)).2 = v i
  fixed : ∀ i ∈ todo, (F.edge (col i) (idx i)).1 = u i
  used : ∀ i, col i ∈ allowed
  free : ∀ i, x ≠ (F.edge (col i) (idx i)).1

private def Reach (F : MatchingFamily C m L R) (u : Fin k → Fin L)
    (v : Fin k → Fin R) (todo : List (Fin k)) (allowed : List (Fin C)) : Prop :=
  ∀ x, (∀ i ∈ todo, x ≠ u i) → Nonempty (Track F u v todo allowed x)

private theorem charge {T : Type} (labels : List T) (hits : Fin m → T → Prop)
    (unique : ∀ t i j, hits i t → hits j t → i=j)
    (total : ∀ i, ∃ t ∈ labels, hits i t) : m ≤ labels.length := by
  classical
  have ex (i : Fin m) : ∃ t : Fin labels.length, hits i (labels.get t) := by
    obtain ⟨t, ht, hit⟩ := total i
    obtain ⟨a, rfl⟩ := List.mem_iff_get.mp ht
    exact ⟨a, hit⟩
  apply Helpers.fin_le_of_injective (fun i => (ex i).choose)
  intro i j eq
  change (ex i).choose = (ex j).choose at eq
  exact unique _ _ _ ((ex i).choose_spec) (eq.symm ▸ (ex j).choose_spec)

/-- Each fresh colour frees at least m-k original slots unless it augments.
Each released vertex has its own witness, which uses this colour just once. -/
private theorem grow {F : MatchingFamily C m L R} {u : Fin k → Fin L}
    {v : Fin k → Fin R} (hv : Distinct v) (hk : k < m)
    (todo : List (Fin k)) (allowed : List (Fin C))
    (budget : todo.length < (m-k)*(C-allowed.length)) (nd : todo.Nodup)
    (reach : Reach F u v todo allowed) : F.HasPartialRainbow (k+1) := by
  classical
  have hc : allowed.length < C := by
    apply Classical.byContradiction
    intro h
    have : C - allowed.length = 0 := by omega
    simp [this] at budget
  obtain ⟨c, hnew⟩ := Helpers.exists_off_list allowed hc
  let freeLeft (a : Fin m) := ∀ i ∈ todo, (F.edge c a).1 ≠ u i
  by_cases ext : ∃ a, freeLeft a ∧ ∀ i, (F.edge c a).2 ≠ v i
  · obtain ⟨a, hx, hright⟩ := ext
    obtain ⟨p⟩ := reach _ hx
    have fresh : ∀ i, c ≠ p.col i := fun i he => hnew (he ▸ p.used i)
    have freshRight : ∀ i, (F.edge c a).2 ≠ (F.edge (p.col i) (p.idx i)).2 := by
      intro i hi
      exact hright i (hi.trans (p.rights i))
    have distinctRight : Distinct (fun i => (F.edge (p.col i) (p.idx i)).2) := by
      simpa only [p.rights] using hv
    refine ⟨Fin.cases c p.col, Fin.cases a p.idx, prepend_distinct p.colors fresh, ?_⟩
    intro i j hij
    have hleft := prepend_distinct p.lefts p.free i j hij
    have hright := prepend_distinct distinctRight freshRight i j hij
    induction i using Fin.cases <;> induction j using Fin.cases <;>
      exact ⟨hleft, hright⟩
  let freed (i : Fin k) := ∃ a, freeLeft a ∧ (F.edge c a).2 = v i
  let remain := todo.filter (fun i => decide (¬ freed i))
  let visited := (List.finRange k).filter (fun i => decide (i ∉ remain))
  have sub : remain ⊆ todo := fun _ h => (List.mem_filter.mp h).1
  have hrnd : remain.Nodup := nd.filter _
  have vmem (i : Fin k) : i ∈ visited ↔ i ∉ remain := by simp [visited]
  have bound : remain.length + visited.length ≤ k := by
    have disj : (remain ++ visited).Nodup := by
      apply List.pairwise_append.mpr
      exact ⟨hrnd, (List.nodup_finRange k).filter _, fun i hi j hj eq => (vmem j).mp hj (eq ▸ hi)⟩
    have h := disj.length_le_of_subset (l₂ := List.finRange k) (fun i _ => List.mem_finRange i)
    simpa using h
  let labels : List (Fin L ⊕ Fin R) :=
    (todo.map (fun i => Sum.inl (u i))) ++ (visited.map (fun i => Sum.inr (v i)))
  let hits (a : Fin m) : Fin L ⊕ Fin R → Prop
    | .inl x => (F.edge c a).1 = x
    | .inr y => (F.edge c a).2 = y
  have charged := charge labels hits (by
    intro t i j hi hj
    apply Classical.byContradiction
    intro hn
    cases t with
    | inl x => exact F.left_inj _ _ _ hn (hi.trans hj.symm)
    | inr y => exact F.right_inj _ _ _ hn (hi.trans hj.symm)) (by
      intro a
      by_cases hx : freeLeft a
      · have hr : ∃ i, (F.edge c a).2 = v i := Classical.byContradiction fun h =>
          ext ⟨a, hx, fun i eq => h ⟨i, eq⟩⟩
        obtain ⟨i, eq⟩ := hr
        have hm : i ∉ remain := by
          intro hm
          have hn : ¬freed i := of_decide_eq_true (List.mem_filter.mp hm).2
          exact hn ⟨a,hx,eq⟩
        exact ⟨.inr (v i), List.mem_append_right _ (List.mem_map.mpr ⟨i,(vmem i).mpr hm,rfl⟩), eq⟩
      · have ex : ∃ i ∈ todo, (F.edge c a).1 = u i := Classical.byContradiction fun h =>
          hx (fun i hi eq => h ⟨i,hi,eq⟩)
        obtain ⟨i, hi, eq⟩ := ex
        exact ⟨.inl (u i), List.mem_append_left _ (List.mem_map.mpr ⟨i,hi,rfl⟩), eq⟩)
  simp only [labels, List.length_append, List.length_map] at charged
  have shrinks : remain.length < todo.length := by omega
  have step : C-allowed.length = (C-(c::allowed).length)+1 := by simp; omega
  rw [step, Nat.mul_add, Nat.mul_one] at budget
  apply grow (u := u) hv hk remain (c::allowed) (by omega) hrnd
  intro x hfree
  by_cases h : ∃ t ∈ todo, x = u t
  · obtain ⟨t, htodo, heq⟩ := h
    have hf : freed t := Classical.byContradiction fun hn =>
      hfree _ (List.mem_filter.mpr ⟨htodo, decide_eq_true hn⟩) heq
    obtain ⟨a, hx, ht⟩ := hf
    obtain ⟨p⟩ := reach _ hx
    have fresh : ∀ i, c ≠ p.col i := fun i he => hnew (he ▸ p.used i)
    let col' (i : Fin k) := if i = t then c else p.col i
    let idx' (i : Fin k) := if i = t then a else p.idx i
    have edge' (i : Fin k) :
        F.edge (col' i) (idx' i) = if i = t then F.edge c a else F.edge (p.col i) (p.idx i) := by
      by_cases hi : i = t <;> simp [col', idx', hi]
    refine ⟨⟨col', idx', replace_distinct t p.colors fresh, ?_, ?_, ?_, ?_, ?_⟩⟩
    · have h := replace_distinct t p.lefts p.free
      intro i j hij
      have := h i j hij
      simpa only [edge', apply_ite (fun e : Fin L × Fin R => e.1)] using this
    · intro i
      by_cases hi : i = t
      · simpa [edge', hi] using ht
      · simpa [edge', hi] using p.rights i
    · intro i hi
      have hne : i ≠ t := fun h => hfree _ hi (heq.trans (congrArg u h.symm))
      simpa [edge', hne] using p.fixed i (sub hi)
    · intro i
      by_cases hi : i = t <;> simp [col', hi, p.used]
    · intro i
      by_cases hi : i = t
      · simpa [heq, edge', hi] using Ne.symm (hx t htodo)
      · have h := p.lefts t i (Ne.symm hi)
        simpa [heq, edge', hi, p.fixed t htodo] using h
  · obtain ⟨q⟩ := reach x (fun i hi eq => h ⟨i,hi,eq⟩)
    exact ⟨{ q with fixed := fun i hi => q.fixed i (sub hi)
                    used := fun i => List.mem_cons_of_mem c (q.used i) }⟩
termination_by todo.length
decreasing_by exact shrinks

/-- The unused colours supply more potential new slots than the current matching occupies. -/
theorem augment_product {C m L R k : Nat} {F : MatchingFamily C m L R}
    (hk : k < m) (hc : k < (m-k)*(C-k)) (p : F.HasPartialRainbow k) :
    F.HasPartialRainbow (k+1) := by
  obtain ⟨col, idx, hcol, hmatch⟩ := p
  let u (i : Fin k) := (F.edge (col i) (idx i)).1
  let v (i : Fin k) := (F.edge (col i) (idx i)).2
  have hv : Distinct v := fun i j h => (hmatch i j h).2
  apply grow (u := u) hv hk
    (List.finRange k) ((List.finRange k).map col) (by simpa using hc) (List.nodup_finRange k)
  intro x hx
  refine ⟨⟨col, idx, hcol, fun i j h => (hmatch i j h).1, fun _ => rfl,
    fun _ _ => rfl, ?_, fun i => hx i (List.mem_finRange i)⟩⟩
  intro i
  exact List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩

theorem augment {C m L R k : Nat} {F : MatchingFamily C m L R}
    (hk : k < m) (hc : 2*k < C) (p : F.HasPartialRainbow k) : F.HasPartialRainbow (k+1) := by
  apply augment_product hk _ p
  have hm : 1 ≤ m-k := by omega
  have hh := Nat.mul_le_mul_right (C-k) hm
  simp only [Nat.one_mul] at hh
  omega

end AharoniBerger.Drisko

namespace AharoniBerger.Solution

/-- Every family of `2*n-1` bipartite matchings of size `n` has an `n`-edge rainbow. -/
theorem drisko_bipartite : Target_Drisko_Bipartite := by
  intro n hn L R F
  have growTo (k : Nat) (hkn : k ≤ n) : F.HasPartialRainbow k := by
    induction k with
    | zero => exact ⟨Fin.elim0, Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    | succ k ih => exact Drisko.augment (by omega) (by omega) (ih (by omega))
  exact growTo n (Nat.le_refl n)

end AharoniBerger.Solution
