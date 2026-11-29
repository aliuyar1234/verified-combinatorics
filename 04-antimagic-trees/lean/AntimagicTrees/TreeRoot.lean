import AntimagicTrees.Defs

namespace AntimagicTrees

/-- End vertex and length of a walk starting at a fixed root. -/
inductive WalkFrom {n} (T : FinTree n) (r : Fin n) : Fin n → Nat → Prop
  | nil : WalkFrom T r r 0
  | step {u v k} : WalkFrom T r u k → T.adj u v = true → WalkFrom T r v (k+1)

private theorem walk_exists {n} (T : FinTree n) (r v : Fin n) :
    ∃ k, WalkFrom T r v k := by
  obtain ⟨l, hfirst, hlast, hadj⟩ := T.connected r v
  have hpos : 0 < l.length := by
    cases l <;> simp_all
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hpos] at hfirst
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hlast
  have hwalk (i : Nat) (hi : i < l.length) : WalkFrom T r l[i] i := by
    induction i with
    | zero => simpa [Option.some.inj hfirst] using (WalkFrom.nil : WalkFrom T r r 0)
    | succ i ih => exact .step (ih (by omega)) (hadj i hi)
  exact ⟨_, (Option.some.inj hlast) ▸ hwalk (l.length-1) (by omega)⟩

private theorem least_exists (P : Nat → Prop) (ex : ∃ k, P k) :
    ∃ k, P k ∧ ∀ j, P j → k ≤ j := by
  obtain ⟨k,h⟩ := ex
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases lower : ∃ j, j < k ∧ P j
    · obtain ⟨j,hj,hp⟩ := lower
      exact ih j hj hp
    · exact ⟨k,h,fun j hp => by
        exact Nat.le_of_not_lt (fun hj => lower ⟨j,hj,hp⟩)⟩

noncomputable def depth {n} (T : FinTree n) (r v : Fin n) : Nat :=
  Classical.choose (least_exists _ (walk_exists T r v))

private theorem depth_spec {n} (T : FinTree n) (r v : Fin n) :
    WalkFrom T r v (depth T r v) ∧ ∀ k, WalkFrom T r v k → depth T r v ≤ k :=
  Classical.choose_spec (least_exists _ (walk_exists T r v))

private theorem predecessor {n} (T : FinTree n) (r v : Fin n) (hne : v ≠ r) :
    ∃ u, T.adj u v = true ∧ depth T r u < depth T r v := by
  have hw := (depth_spec T r v).1
  generalize hd : depth T r v = d at hw
  cases hw with
  | nil => exact False.elim (hne rfl)
  | @step u _ k prev adj =>
    exact ⟨u, adj, by have := (depth_spec T r u).2 k prev; omega⟩

/-- The root is its own parent. Every other vertex has a parent closer to the root. -/
noncomputable def parent {n} (T : FinTree n) (r v : Fin n) : Fin n :=
  if h : v = r then r else Classical.choose (predecessor T r v h)

theorem parent_spec {n} (T : FinTree n) (r v : Fin n) (h : v ≠ r) :
    T.adj (parent T r v) v = true ∧ depth T r (parent T r v) < depth T r v := by
  simp only [parent, h]
  exact Classical.choose_spec (predecessor T r v h)

def orderedEdge {n} (u v : Fin n) : Fin n × Fin n :=
  if u.val < v.val then (u,v) else (v,u)

def nonroots {n} (r : Fin n) : List (Fin n) := (List.finRange n).erase r

theorem mem_nonroots {n} (r v : Fin n) : v ∈ nonroots r ↔ v ≠ r := by
  by_cases h : v = r
  · subst v
    simp [nonroots, (List.nodup_finRange n).not_mem_erase]
  · simp [nonroots, List.mem_erase_of_ne h, h]

noncomputable def parentEdge {n} (T : FinTree n) (r v : Fin n) :=
  orderedEdge (parent T r v) v

private theorem edges_iff {n} (T : FinTree n) (u v : Fin n) :
    (u,v) ∈ T.edges ↔ u.val < v.val ∧ T.adj u v = true := by
  simp [FinTree.edges, edgeList, List.mem_flatMap]

private theorem orderedEdge_mem {n} (T : FinTree n) {u v : Fin n}
    (h : T.adj u v = true) : orderedEdge u v ∈ T.edges := by
  have ne : u ≠ v := fun eq => by subst v; simp [T.loopless] at h
  have neval : u.val ≠ v.val := fun eq => ne (Fin.ext eq)
  unfold orderedEdge
  split
  · exact (edges_iff ..).2 ⟨by assumption,h⟩
  · exact (edges_iff ..).2 ⟨by omega, T.symm v u ▸ h⟩

private theorem orderedEdge_eq {n} {a b c d : Fin n}
    (he : orderedEdge a b = orderedEdge c d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  unfold orderedEdge at he
  split at he <;> split at he <;> simp_all

theorem parentEdge_injective {n} (T : FinTree n) (r : Fin n) {u v : Fin n}
    (hu : u ≠ r) (hv : v ≠ r) (he : parentEdge T r u = parentEdge T r v) : u = v := by
  rcases orderedEdge_eq he with h | ⟨h1,h2⟩
  · exact h.2
  · have lu := (parent_spec T r u hu).2
    have lv := (parent_spec T r v hv).2
    rw [h1] at lu
    rw [← h2] at lv
    omega

/-- A duplicate-free list injected by inclusion into an equal-length list exhausts it. -/
theorem perm_of_subset_length {α : Type} [DecidableEq α] {xs ys : List α}
    (hnd : xs.Nodup) (hs : ∀ x ∈ xs, x ∈ ys) (hlen : xs.length = ys.length) :
    xs.Perm ys := by
  induction xs generalizing ys with
  | nil => have : ys = [] := List.length_eq_zero_iff.mp hlen.symm; subst ys; exact .nil
  | cons x xs ih =>
    have ⟨hnot,ht⟩ := List.nodup_cons.mp hnd
    have hx := hs x (by simp)
    have sub (y) (hy : y ∈ xs) : y ∈ ys.erase x := by
      have ne : y ≠ x := fun h => hnot (h ▸ hy)
      exact (List.mem_erase_of_ne ne).2 (hs y (by simp [hy]))
    have len : xs.length = (ys.erase x).length := by simp [List.length_erase_of_mem hx] at *; omega
    exact ((ih ht sub len).cons x).trans (List.perm_cons_erase hx).symm

theorem parentEdges_perm {n} (T : FinTree n) (r : Fin n) :
    ((nonroots r).map (parentEdge T r)).Perm T.edges := by
  apply perm_of_subset_length
  · apply List.pairwise_map.mpr
    exact ((List.nodup_finRange n).erase r).imp_of_mem fun ha hb hab he =>
      hab (parentEdge_injective T r ((mem_nonroots ..).1 ha) ((mem_nonroots ..).1 hb) he)
  · intro e he
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp he
    exact orderedEdge_mem T (parent_spec T r v ((mem_nonroots ..).1 hv)).1
  · simp [nonroots, List.length_erase_of_mem (List.mem_finRange r), FinTree.edges, T.edgeCount_eq]

theorem closer_neighbor_unique {n} (T : FinTree n) (r v u : Fin n)
    (h : T.adj u v = true) (lt : depth T r u < depth T r v) : u = parent T r v := by
  obtain ⟨w,hw,he⟩ := List.mem_map.mp ((parentEdges_perm T r).mem_iff.mpr (orderedEdge_mem T h))
  rcases orderedEdge_eq he with ⟨hp,rfl⟩ | ⟨hp,rfl⟩
  · exact hp.symm
  · have := (parent_spec T r w ((mem_nonroots ..).1 hw)).2
    rw [hp] at this
    omega

noncomputable def children {n} (T : FinTree n) (r v : Fin n) : List (Fin n) :=
  (nonroots r).filter fun w => decide (parent T r w = v)

private theorem incidence {n} (T : FinTree n) (r u v : Fin n) :
    T.adj v u = true ↔ (u ≠ r ∧ parent T r u = v) ∨ (v ≠ r ∧ parent T r v = u) := by
  constructor
  · intro h
    obtain ⟨w,hw,he⟩ := List.mem_map.mp ((parentEdges_perm T r).mem_iff.mpr (orderedEdge_mem T h))
    rcases orderedEdge_eq he with ⟨hp,rfl⟩ | ⟨hp,rfl⟩
    · exact .inl ⟨(mem_nonroots ..).1 hw,hp⟩
    · exact .inr ⟨(mem_nonroots ..).1 hw,hp⟩
  · rintro (⟨hu,hp⟩ | ⟨hv,hp⟩)
    · exact hp ▸ (parent_spec T r u hu).1
    · rw [T.symm]; exact hp ▸ (parent_spec T r v hv).1

theorem degree_children {n} (T : FinTree n) (r v : Fin n) :
    T.deg v = (children T r v).length + (if v = r then 0 else 1) := by
  let ns := (List.finRange n).filter fun u => T.adj v u
  let ps := if v = r then [] else [parent T r v]
  have hperm : ns.Perm (ps ++ children T r v) := by
    apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange n).filter _) ?_).2
    · intro u
      change u ∈ (List.finRange n).filter _ ↔ _
      simp only [List.mem_filter, List.mem_finRange, true_and, incidence T r u v]
      by_cases h : v = r <;> simp [ps,h,children,mem_nonroots,or_comm,eq_comm]
    · have hc : (children T r v).Nodup := ((List.nodup_finRange n).erase r).filter _
      by_cases h : v = r
      · simpa [ps,h] using hc
      · have exc : parent T r v ∉ children T r v := by
          intro hm
          obtain ⟨hw,hp⟩ := List.mem_filter.mp hm
          have h1 := (parent_spec T r (parent T r v) ((mem_nonroots ..).1 hw)).2
          have h2 := (parent_spec T r v h).2
          rw [of_decide_eq_true hp] at h1
          omega
        simpa [ps,h] using And.intro exc hc
  have len := hperm.length_eq
  change ns.length = _
  by_cases h : v = r <;> simpa [ps,h,Nat.add_comm] using len

private theorem self_not_child {n} (T : FinTree n) (r v : Fin n) :
    v ∉ children T r v := by
  intro hm
  obtain ⟨hmem,hpar⟩ := List.mem_filter.mp hm
  have lt := (parent_spec T r v ((mem_nonroots ..).1 hmem)).2
  rw [of_decide_eq_true hpar] at lt
  omega

private theorem incidence_edge {n} (T : FinTree n) (r w v : Fin n) :
    ((parentEdge T r w).1 = v ∨ (parentEdge T r w).2 = v) ↔
    w = v ∨ parent T r w = v := by
  unfold parentEdge orderedEdge
  split <;> simp [or_comm]

/-- Direct equality of natural-number vertex sums, before any reduction modulo the order. -/
theorem vertexSum_rooted {n} (T : FinTree n) (r v : Fin n)
    (f : Fin n × Fin n → Nat) :
    vertexSum T f v =
      (if v = r then 0 else f (parentEdge T r v)) +
      ((children T r v).map fun w => f (parentEdge T r w)).sum := by
  let hit := fun e : Fin n × Fin n => decide (e.1 = v ∨ e.2 = v)
  let own := if v = r then [] else [v]
  have hperm : ((nonroots r).filter (hit ∘ parentEdge T r)).Perm (own ++ children T r v) := by
    apply (List.perm_ext_iff_of_nodup (((List.nodup_finRange n).erase r).filter _) ?_).2
    · intro w
      simp only [List.mem_filter, mem_nonroots, Function.comp_apply, hit,
        decide_eq_true_eq, incidence_edge, List.mem_append, children]
      change (w ∈ nonroots r ∧ (w = v ∨ parent T r w = v)) ↔ w ∈ own ∨ (w ≠ r ∧ parent T r w = v)
      rw [mem_nonroots]
      by_cases hr : v = r <;> by_cases hv : w = v <;> simp_all [own]
    · have hc : (children T r v).Nodup := ((List.nodup_finRange n).erase r).filter _
      by_cases h : v = r
      · simpa [own,h] using hc
      · simpa [own,h] using And.intro (self_not_child T r v) hc
  have he := (((parentEdges_perm T r).filter hit).map f).sum_nat.symm
  rw [List.filter_map, List.map_map] at he
  change (List.map f (T.edges.filter hit)).sum = _
  rw [he, (hperm.map (f ∘ parentEdge T r)).sum_nat]
  by_cases h : v = r <;> simp [own,h,Function.comp_def]

/-- Vertex labels are a permutation of the residues with zero at the chosen root. -/
def RootBijection {n} (r : Fin n) (g : Fin n → Fin n) : Prop :=
  (g r).val = 0 ∧ (∀ a b, g a = g b → a = b) ∧ ∀ y, ∃ x, g x = y

noncomputable def edgeLabels {n} (T : FinTree n) (r : Fin n) (g : Fin n → Fin n)
    (e : Fin n × Fin n) : Nat := by
  classical
  exact if h : ∃ v ∈ nonroots r, parentEdge T r v = e then (g (Classical.choose h)).val else 0

theorem edgeLabels_parent {n} (T : FinTree n) (r v : Fin n) (g : Fin n → Fin n)
    (h : v ≠ r) : edgeLabels T r g (parentEdge T r v) = (g v).val := by
  have ex : ∃ w ∈ nonroots r, parentEdge T r w = parentEdge T r v :=
    ⟨v,(mem_nonroots ..).2 h,rfl⟩
  have ⟨hw,he⟩ := Classical.choose_spec ex
  simp only [edgeLabels, ex, ↓reduceDIte]
  rw [parentEdge_injective T r ((mem_nonroots ..).1 hw) h he]

theorem edgeLabels_valid {n} (T : FinTree n) (r : Fin n) {g : Fin n → Fin n}
    (hg : RootBijection r g) : IsValidEdgeBijection T (edgeLabels T r g) := by
  have repr (e) (he : e ∈ T.edges) := List.mem_map.mp ((parentEdges_perm T r).mem_iff.mpr he)
  constructor
  · intro e he
    obtain ⟨w,hw,rfl⟩ := repr e he
    have hne := (mem_nonroots ..).1 hw
    rw [edgeLabels_parent T r w g hne]
    have nonzero : (g w).val ≠ 0 := fun h => hne (hg.2.1 w r (Fin.ext (h.trans hg.1.symm)))
    have := (g w).isLt
    omega
  · intro e d he hd eq
    obtain ⟨u,hu,rfl⟩ := repr e he
    obtain ⟨v,hv,rfl⟩ := repr d hd
    rw [edgeLabels_parent T r u g ((mem_nonroots ..).1 hu),
      edgeLabels_parent T r v g ((mem_nonroots ..).1 hv)] at eq
    rw [hg.2.1 u v (Fin.ext eq)]

private theorem incoming_valid {n} (T : FinTree n) (r v : Fin n) (h : v ≠ r) :
    parentEdge T r v ∈ T.edges := orderedEdge_mem T (parent_spec T r v h).1

noncomputable def vertexLabels {n} (T : FinTree n) (r : Fin n) {f : Fin n × Fin n → Nat}
    (hf : IsValidEdgeBijection T f) (v : Fin n) : Fin n :=
  if h : v = r then ⟨0, Nat.zero_lt_of_lt r.isLt⟩
  else ⟨f (parentEdge T r v), by
    have := (hf.1 _ (incoming_valid T r v h)).2
    have := r.isLt
    omega⟩

private theorem fin_onto {n} (g : Fin n → Fin n) (hi : ∀ a b, g a = g b → a = b) :
    ∀ y, ∃ x, g x = y := by
  have perm : ((List.finRange n).map g).Perm (List.finRange n) := by
    apply perm_of_subset_length
    · exact List.pairwise_map.mpr ((List.nodup_finRange n).imp fun h e => h (hi _ _ e))
    · exact fun y _ => List.mem_finRange y
    · simp
  intro y
  obtain ⟨x,_,hx⟩ := List.mem_map.mp (perm.mem_iff.mpr (List.mem_finRange y))
  exact ⟨x,hx⟩

theorem vertexLabels_bijective {n} (T : FinTree n) (r : Fin n) {f : Fin n × Fin n → Nat}
    (hf : IsValidEdgeBijection T f) : RootBijection r (vertexLabels T r hf) := by
  have hinj : ∀ u v, vertexLabels T r hf u = vertexLabels T r hf v → u = v := by
    intro u v eq
    have he := congrArg Fin.val eq
    by_cases hu : u = r <;> by_cases hv : v = r
    · exact hu.trans hv.symm
    · have := (hf.1 _ (incoming_valid T r v hv)).1
      simp [vertexLabels, hu, hv] at he
      omega
    · have := (hf.1 _ (incoming_valid T r u hu)).1
      simp [vertexLabels, hu, hv] at he
      omega
    · simp [vertexLabels,hu,hv] at he
      exact parentEdge_injective T r hu hv (hf.2 _ _ (incoming_valid T r u hu)
        (incoming_valid T r v hv) he)
  exact ⟨by simp [vertexLabels],hinj,fin_onto _ hinj⟩

noncomputable def rootedSum {n} (T : FinTree n) (r : Fin n) (g : Fin n → Fin n) (v : Fin n) :=
  (g v).val + ((children T r v).map fun w => (g w).val).sum

theorem rootedSum_agrees {n} (T : FinTree n) (r v : Fin n)
    (g : Fin n → Fin n) (f : Fin n × Fin n → Nat) (hr : (g r).val = 0)
    (matchEdge : ∀ w, w ≠ r → f (parentEdge T r w) = (g w).val) :
    vertexSum T f v = rootedSum T r g v := by
  rw [vertexSum_rooted T r v]
  unfold rootedSum
  congr 1
  · by_cases hv : v = r <;> simp_all
  · congr 1
    apply List.map_congr_left
    intro w hw
    exact matchEdge w ((mem_nonroots ..).1 (List.mem_filter.mp hw).1)

/-- Meng's rooted reformulation for the frozen graph definitions, for any choice of root. -/
theorem edgeGraceful_iff_rooted {n} (T : FinTree n) (r : Fin n) :
    IsEdgeGraceful T ↔ ∃ g : Fin n → Fin n, RootBijection r g ∧
      ∀ u v, rootedSum T r g u % n = rootedSum T r g v % n → u = v := by
  constructor
  · rintro ⟨f,hf,hi⟩
    let g := vertexLabels T r hf
    have hg := vertexLabels_bijective T r hf
    have agree (v) := rootedSum_agrees T r v g f hg.1 (fun w hw => by simp [g,vertexLabels,hw])
    exact ⟨g,hg,fun u v e => hi u v (by rwa [agree,agree])⟩
  · rintro ⟨g,hg,hi⟩
    have agree (v) := rootedSum_agrees T r v g (edgeLabels T r g) hg.1
      (fun w hw => edgeLabels_parent T r w g hw)
    exact ⟨_,edgeLabels_valid T r hg,fun u v e => hi u v (by rwa [← agree,← agree])⟩

end AntimagicTrees
