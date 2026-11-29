import AntimagicTrees.ForestPlan

namespace AntimagicTrees

private def fixedReflect (q x : Nat) := if x=q then q else q-x

private theorem fixed_sum (q : Nat) (xs : List Nat) (bound : ∀ x ∈ xs, x≤q) :
    (xs.map (fixedReflect q)).sum+xs.sum=xs.length*q+(xs.filter (· == q)).length*q := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have ht := ih (fun y hy => bound y (by simp [hy]))
    have hx := bound x (by simp)
    by_cases e : x=q <;> simp [fixedReflect,e,Nat.add_mul] at * <;> omega

private theorem length_filter_single {α : Type} [DecidableEq α] (xs : List α) (p : α → Bool) (e : α)
    (nd : xs.Nodup) (only : ∀ x ∈ xs, p x=true ↔ x=e) :
    (xs.filter p).length=(if e ∈ xs then 1 else 0) := by
  classical
  by_cases he : e ∈ xs
  · have perm : ([e] : List α).Perm (xs.filter p) := by
      apply (List.perm_ext_iff_of_nodup (by simp) (nd.filter _)).2
      intro x; simp only [List.mem_filter,List.mem_singleton]; constructor
      · intro eq; subst x; exact ⟨he,(only _ he).2 rfl⟩
      · rintro ⟨hx,b⟩; exact (only x hx).1 b
    simpa [he] using perm.length_eq.symm
  · have empty : xs.filter p=[] := List.filter_eq_nil_iff.mpr (fun x hx hp => he (((only x hx).1 hp) ▸ hx))
    simp [empty,he]

/-- The maximum edge keeps its label under reflection; its two endpoints each receive
    one extra copy of the modulus in the sum of the original and reflected totals. -/
theorem fixed_reflection_separates {q} (T : FinTree (q+1)) (f : Fin (q+1) × Fin (q+1) → Nat)
    (hf : IsValidEdgeBijection T f) (hq : 0<q) (c z r k : Fin (q+1))
    (maximum : parentEdge T r z ∈ T.edges) (atMax : f (parentEdge T r z)=q)
    (parentZ : parent T r z=c) (rc : r≠c) (rz : r≠z)
    (defect : T.deg r≠T.deg k+(if k=c ∨ k=z then 1 else 0))
    (separates : ∀ u v, vertexSum T f u%q=vertexSum T f v%q →
      u=v ∨ (u=r ∧ v=k) ∨ (u=k ∧ v=r)) : IsAntimagic T := by
  by_cases collision : vertexSum T f r=vertexSum T f k
  · let g := fixedReflect q ∘ f
    have range (e) (he : e ∈ T.edges) : 1≤f e ∧ f e≤q := by simpa using hf.1 e he
    have bij : IsValidEdgeBijection T g := by
      constructor
      · intro e he
        have h := range e he
        change 1≤fixedReflect q (f e) ∧ fixedReflect q (f e)≤(q+1)-1
        by_cases eq : f e=q <;> simp [fixedReflect,eq] <;> omega
      · intro e t he ht eq
        apply hf.2 e t he ht
        have l := range e he; have k := range t ht
        by_cases a : f e=q <;> by_cases b : f t=q <;> simp [g,Function.comp_def,fixedReflect,a,b] at eq <;> omega
    have weights (v) : vertexSum T g v+vertexSum T f v =
        T.deg v*q+(if v=c ∨ v=z then 1 else 0)*q := by
      let inc := T.edges.filter fun e => decide (e.1=v ∨ e.2=v)
      have cnt : inc.length=T.deg v := by
        have eq := vertexSum_rooted T v v (fun _ => 1)
        change (inc.map fun _ => 1).sum=_ at eq
        simp [List.map_const',List.sum_replicate_nat] at eq
        have de := degree_children T v v; simp at de; exact eq.trans de.symm
      have included (e) (he : e ∈ inc) := (List.mem_filter.mp he).1
      have only (e) (he : e ∈ inc) : (f e == q)=true ↔ e=parentEdge T r z := by
        constructor
        · intro eq; exact hf.2 _ _ (included e he) maximum ((eq_of_beq eq).trans atMax.symm)
        · intro eq; simp [eq,atMax]
      have maxInc : parentEdge T r z ∈ inc ↔ v=c ∨ v=z := by
        dsimp only [inc]
        rw [List.mem_filter]
        rw [and_iff_right maximum]
        simp only [decide_eq_true_eq,parentEdge,parentZ]
        unfold orderedEdge; split <;> simp <;> grind
      have eq := fixed_sum q (inc.map f) (fun x hx => by
        obtain ⟨e,he,rfl⟩ := List.mem_map.mp hx; exact (range e (included e he)).2)
      rw [List.filter_map,List.length_map,List.length_map,cnt,
        length_filter_single inc ((fun x => x == q) ∘ f) (parentEdge T r z) ((edgeList_nodup T.adj).filter _) only] at eq
      simp only [maxInc,List.map_map] at eq
      exact eq
    have negMod (v) : vertexSum T f v%q =
        if vertexSum T g v%q=0 then 0 else q-vertexSum T g v%q := by
      apply opposite_residue _ _ _ hq
      rw [Nat.add_comm,weights]; simp [Nat.add_mod]
    apply two_zero_residues_antimagic bij q r k
    · intro u v e
      exact separates u v (by rw [negMod u,negMod v,e])
    · intro eq
      have wr := weights r; have wz := weights k
      simp [rc,rz] at wr
      apply defect
      apply Nat.eq_of_mul_eq_mul_right hq
      rw [Nat.add_mul]; omega
  · exact two_zero_residues_antimagic hf q r k separates collision

end AntimagicTrees
