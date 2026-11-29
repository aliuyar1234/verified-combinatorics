import TuzaSplit.DegreeThree

namespace TuzaSplit

/-- Isolate one center and remove the selected (increasing) clique bases. -/
def FinGraph.eliminate (G : FinGraph n) (x : Fin n) (M : List (Edge n)) : FinGraph n where
  adj a b := G.adj a b && (a != x && b != x && !M.contains (EGP.key a b))
  loopless a := by simp [G.loopless]
  symm a b := by rw [G.symm,EGP.key_comm]; simp [Bool.and_comm]

private theorem tri_edges_iff (G : FinGraph n) (t : Triangle n) :
    G.IsTri t ↔ t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ ∀ e ∈ triEdges t, G.adj e.1 e.2 = true := by
  constructor
  · rintro ⟨h₁,h₂,ab,bc,ac⟩
    refine ⟨h₁,h₂,fun e he => ?_⟩
    simp only [triEdges,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl <;> assumption
  · rintro ⟨h₁,h₂,h⟩
    exact ⟨h₁,h₂,h _ List.mem_cons_self,h (t.2.1,t.2.2) (by simp [triEdges]),h (t.1,t.2.2) (by simp [triEdges])⟩

private theorem edge_order {t : Triangle n} (hab : t.1 < t.2.1) (hbc : t.2.1 < t.2.2)
    {e : Edge n} (he : e ∈ triEdges t) : e.1 ≤ e.2 := by
  simp only [triEdges,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl|rfl|rfl <;> dsimp only <;> omega

private theorem residual_spec {G : FinGraph n} {x : Fin n} {M : List (Edge n)} {t : Triangle n} :
    (G.eliminate x M).IsTri t ↔ G.IsTri t ∧
      ∀ e ∈ triEdges t, e.1 ≠ x ∧ e.2 ≠ x ∧ e ∉ M := by
  rw [tri_edges_iff,tri_edges_iff]
  constructor
  · rintro ⟨ab,bc,all⟩
    have each e (he : e ∈ triEdges t) := all e he
    refine ⟨⟨ab,bc,fun e he => (Bool.and_eq_true_iff.mp (each _ he)).1⟩,fun e he => ?_⟩
    simpa [FinGraph.eliminate,EGP.key,edge_order ab bc he,and_assoc] using
      (Bool.and_eq_true_iff.mp (each _ he)).2
  · rintro ⟨⟨ab,bc,all⟩,fresh⟩
    refine ⟨ab,bc,fun e he => ?_⟩
    have ⟨a,b,m⟩ := fresh e he
    simp [FinGraph.eliminate,EGP.key,edge_order ab bc he,all e he,a,b,m]

/-- A residual packing can be prefixed with a whole matching at the eliminated
vertex. The vertices may have arbitrary labels and arbitrary other neighbors. -/
theorem elimination_packing (G : FinGraph n) (x : Fin n) (M : List (Edge n))
    (legal : ∀ e ∈ M, e.1 < e.2 ∧ G.adj e.1 e.2 = true ∧
      G.adj x e.1 = true ∧ G.adj x e.2 = true)
    (matching : M.Pairwise (fun e f =>
      e.1 ≠ f.1 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2))
    (p : List (Triangle n)) (valid : ∀ t ∈ p, (G.eliminate x M).IsTri t)
    (dis : p.Pairwise TriEdgeDisjoint) :
    ∃ q : List (Triangle n), q.length = M.length + p.length ∧
      (∀ t ∈ q, G.IsTri t) ∧ q.Pairwise TriEdgeDisjoint := by
  have ne {a} (h : G.adj x a = true) : x ≠ a := by rintro rfl; simp [G.loopless] at h
  have spec e (he : e ∈ M) := EGP.triple_spec (v := x) (legal e he).1
    (ne (legal e he).2.2.1) (ne (legal e he).2.2.2)
  have different (a b : Fin n) (h : a ≠ b) : EGP.key x a ≠ EGP.key x b := by
    rcases EGP.key_cases x a with h'|h' <;> rcases EGP.key_cases x b with h''|h'' <;> grind
  have nbase (e : Edge n) (he : e ∈ M) (a : Fin n) : EGP.key x a ≠ e := by
    have := ne (legal e he).2.2.1
    have := ne (legal e he).2.2.2
    rcases EGP.key_cases x a with h|h <;> grind
  let more := M.map (EGP.triple x)
  have pairwise : more.Pairwise TriEdgeDisjoint := by
    apply List.pairwise_map.mpr
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij f hf hg
    have hi' := List.getElem_mem (l := M) hi
    have hj' := List.getElem_mem (l := M) hj
    have ⟨a,b,c,d⟩ := List.pairwise_iff_getElem.mp matching i j hi hj hij
    rcases ((spec _ hi').2.2 f).mp hf with h|h|h <;> rcases ((spec _ hj').2.2 f).mp hg with g|g|g
    all_goals first
      | exact a (congrArg Prod.fst (h.symm.trans g))
      | exact nbase _ hi' _ (g.symm.trans h)
      | exact nbase _ hj' _ (h.symm.trans g)
      | exact different _ _ a (h.symm.trans g)
      | exact different _ _ b (h.symm.trans g)
      | exact different _ _ c (h.symm.trans g)
      | exact different _ _ d (h.symm.trans g)
  refine ⟨more ++ p,by simp [more],?_,List.pairwise_append.mpr ⟨pairwise,dis,?_⟩⟩
  · intro t ht
    rcases List.mem_append.mp ht with h|h
    · obtain ⟨e,he,rfl⟩ := List.mem_map.mp h
      have ⟨_,ab,xa,xb⟩ := legal e he
      have ⟨lt,lt',keys⟩ := spec _ he
      refine (tri_edges_iff _ _).mpr ⟨lt,lt',fun f hf => ?_⟩
      rcases (keys f).mp hf with rfl|rfl|rfl
      · exact ab
      · rcases EGP.key_cases x e.1 with h|h <;> rw [h] <;> first | exact xa | exact (G.symm _ _).trans xa
      · rcases EGP.key_cases x e.2 with h|h <;> rw [h] <;> first | exact xb | exact (G.symm _ _).trans xb
    · exact (residual_spec.mp (valid _ h)).1
  · intro s hs t ht f hf hg
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hs
    have ⟨a,b,m⟩ := (residual_spec.mp (valid _ ht)).2 _ hg
    rcases ((spec _ he).2.2 f).mp hf with h|h|h
    · exact m (h ▸ he)
    · rcases EGP.key_cases x e.1 with eq|eq <;> grind
    · rcases EGP.key_cases x e.2 with eq|eq <;> grind

/-- A cover of an arbitrary specified triangle family extends over an elimination
step. For the cut cover the family consists of outside triangles with crossing
base, so only the crossing members of the matching are charged. -/
theorem elimination_cover (G : FinGraph n) (x : Fin n) (M : List (Edge n))
    (family : Triangle n → Prop) (pay : Edge n → Bool) (N : List (Fin n))
    (legal : ∀ e ∈ M, G.adj e.1 e.2 = true)
    (spokes : ∀ y ∈ N, G.adj x y = true)
    (charged : ∀ t, G.IsTri t → family t → ∀ e ∈ triEdges t, e ∈ M → pay e = true)
    (localCover : ∀ e : Edge n, e.1 < e.2 → e ∉ M →
      G.IsTri (EGP.triple x e) → family (EGP.triple x e) →
      x ≠ e.1 → x ≠ e.2 → e.1 ∈ N ∨ e.2 ∈ N)
    (C : List (Edge n)) (adj : ∀ e ∈ C, G.adj e.1 e.2 = true)
    (covers : ∀ t, (G.eliminate x M).IsTri t → family t → ∃ e ∈ C, HitsTri e t) :
    ∃ D : List (Edge n), D.length = C.length + (M.filter pay).length + N.length ∧
      (∀ e ∈ D, G.adj e.1 e.2 = true) ∧
      (∀ t, G.IsTri t → family t → ∃ e ∈ D, HitsTri e t) := by
  let D := C ++ M.filter pay ++ N.map (EGP.key x)
  refine ⟨D,by simp [D,Nat.add_assoc],?_,?_⟩
  · intro e he
    rcases List.mem_append.mp he with h|h
    · rcases List.mem_append.mp h with h|h
      · exact adj _ h
      · exact legal _ (List.mem_filter.mp h).1
    · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
      rcases EGP.key_cases x y with eq|eq <;> rw [eq] <;>
        first | exact spokes y hy | exact (G.symm _ _).trans (spokes y hy)
  · intro t ht fam
    by_cases blocked : ∃ e ∈ triEdges t, e ∈ M
    · obtain ⟨e,he,hm⟩ := blocked
      exact ⟨e,List.mem_append_left _ (List.mem_append_right _ (List.mem_filter.mpr
        ⟨hm,charged _ ht fam _ he hm⟩)),.inl he⟩
    let cl (a : Fin n) := a != x
    have hind a b (ha : cl a = false) (hb : cl b = false) : G.adj a b = false := by
      simp [cl] at ha hb; simpa [ha,hb] using G.loopless x
    rcases tri_classify G cl hind t ht with all|⟨y,e,rfl,cy,ca,cb,lt,_,_⟩
    · have res : (G.eliminate x M).IsTri t := by
        apply residual_spec.mpr
        refine ⟨ht,fun e he => ⟨?_,?_,fun hm => blocked ⟨e,he,hm⟩⟩⟩
        all_goals simp only [cl,bne_iff_ne] at all
        all_goals simp only [triEdges,List.mem_cons,List.not_mem_nil,or_false] at he
        all_goals rcases he with rfl|rfl|rfl <;> first | exact all.1 | exact all.2.1 | exact all.2.2
      obtain ⟨e,he,hh⟩ := covers t res fam
      exact ⟨e,List.mem_append_left _ (List.mem_append_left _ he),hh⟩
    · have eq : y = x := by simpa [cl] using cy
      subst y
      have na : x ≠ e.1 := by intro h; simp [cl,← h] at ca
      have nb : x ≠ e.2 := by intro h; simp [cl,← h] at cb
      have keys := (EGP.triple_spec lt na nb).2.2
      have unused : e ∉ M := fun hm => blocked ⟨e,(keys _).mpr (.inl rfl),hm⟩
      have add (a : Fin n) (ha : a ∈ N) (edge : EGP.key x a ∈ triEdges (EGP.triple x e)) :
          ∃ f ∈ D, HitsTri f (EGP.triple x e) :=
        ⟨_,List.mem_append_right _ (List.mem_map.mpr ⟨a,ha,rfl⟩),.inl edge⟩
      rcases localCover _ lt unused ht fam na nb with a|b
      · exact add _ a ((keys _).mpr (.inr (.inl rfl)))
      · exact add _ b ((keys _).mpr (.inr (.inr rfl)))

/-- Cost of a cover of a selected family, including charges paid at previous centers. -/
def FamilyBudget (G : FinGraph n) (family : Triangle n → Prop) (spent budget : Nat) : Prop :=
  ∃ C : List (Edge n), spent + C.length ≤ budget ∧
    (∀ e ∈ C, G.adj e.1 e.2 = true) ∧
    ∀ t, G.IsTri t → family t → ∃ e ∈ C, HitsTri e t

/-- The induction invariant of the finite elimination game, in the frozen graph
model. The second family is used for outside triangles with crossing base. -/
def EliminationBound (G : FinGraph n) (family : Triangle n → Prop)
    (m packed first second : Nat) : Prop :=
  ∀ v, G.TriPackingAtMost v →
    m ≤ 2*(packed+v) ∨ FamilyBudget G (fun _ => True) first (2*(packed+v)) ∨
      FamilyBudget G family second (2*(packed+v))

private theorem family_lift (G : FinGraph n) (family : Triangle n → Prop)
    (x : Fin n) (M : List (Edge n)) (pay : Edge n → Bool) (N : List (Fin n))
    (legal : ∀ e ∈ M, G.adj e.1 e.2 = true)
    (spokes : ∀ y ∈ N, G.adj x y = true)
    (charged : ∀ t, G.IsTri t → family t → ∀ e ∈ triEdges t, e ∈ M → pay e = true)
    (localCover : ∀ e : Edge n, e.1 < e.2 → e ∉ M →
      G.IsTri (EGP.triple x e) → family (EGP.triple x e) →
      x ≠ e.1 → x ≠ e.2 → e.1 ∈ N ∨ e.2 ∈ N)
    (child : FamilyBudget (G.eliminate x M) family (spent+(M.filter pay).length+N.length) budget) :
    FamilyBudget G family spent budget := by
  obtain ⟨C,len,adj,covers⟩ := child
  obtain ⟨D,size,valid,hit⟩ := elimination_cover G x M family pay N legal spokes charged localCover C
    (fun e h => (Bool.and_eq_true_iff.mp (adj e h)).1) covers
  exact ⟨D,by omega,valid,hit⟩

/-- One checked matching move transfers the complete two-cover induction
invariant from the smaller residual graph to its predecessor. -/
theorem elimination_bound_step (G : FinGraph n) (x : Fin n) (M : List (Edge n))
    (family : Triangle n → Prop) (pay : Edge n → Bool) (N₁ N₂ : List (Fin n))
    (legal : ∀ e ∈ M, e.1 < e.2 ∧ G.adj e.1 e.2 = true ∧
      G.adj x e.1 = true ∧ G.adj x e.2 = true)
    (matching : M.Pairwise (fun e f => e.1 ≠ f.1 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2))
    (spoke₁ : ∀ y ∈ N₁, G.adj x y = true) (spoke₂ : ∀ y ∈ N₂, G.adj x y = true)
    (charged : ∀ t, G.IsTri t → family t → ∀ e ∈ triEdges t, e ∈ M → pay e = true)
    (local₁ : ∀ e : Edge n, e.1 < e.2 → e ∉ M → G.IsTri (EGP.triple x e) →
      x ≠ e.1 → x ≠ e.2 → e.1 ∈ N₁ ∨ e.2 ∈ N₁)
    (local₂ : ∀ e : Edge n, e.1 < e.2 → e ∉ M → G.IsTri (EGP.triple x e) →
      family (EGP.triple x e) → x ≠ e.1 → x ≠ e.2 → e.1 ∈ N₂ ∨ e.2 ∈ N₂)
    (child : EliminationBound (G.eliminate x M) family m (packed+M.length)
      (first+M.length+N₁.length) (second+(M.filter pay).length+N₂.length)) :
    EliminationBound G family m packed first second := by
  intro v hv
  have extend p hp dp := elimination_packing G x M legal matching p hp dp
  have bound (p : List (Triangle n)) (hp : ∀ t ∈ p, (G.eliminate x M).IsTri t)
      (dp : p.Pairwise TriEdgeDisjoint) : M.length + p.length ≤ v := by
    obtain ⟨q,len,hq,dq⟩ := extend p hp dp
    exact len ▸ packing_length_le G q hq dq hv
  have enough := bound [] (by simp) (by simp)
  have residual : (G.eliminate x M).TriPackingAtMost (v-M.length) := by
    intro ⟨f,real,dis⟩
    let p := (List.finRange (v-M.length+1)).map f
    have hp : ∀ t ∈ p, (G.eliminate x M).IsTri t := by
      intro t ht
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp ht
      exact real i
    have dp : p.Pairwise TriEdgeDisjoint := by
      apply List.pairwise_map.mpr
      apply List.pairwise_iff_getElem.mpr
      intro i j hi hj lt
      apply dis
      intro eq
      have bad := congrArg Fin.val eq
      simp only [List.getElem_finRange] at bad
      change i = j at bad
      omega
    have := bound p hp dp
    simp [p] at this
    omega
  have sum : packed+M.length+(v-M.length) = packed+v := by simp at enough; omega
  have next := child _ residual
  rw [sum] at next
  rcases next with high|one|two
  · exact .inl high
  · apply Or.inr; apply Or.inl
    apply family_lift G (fun _ => True) x M (fun _ => true) N₁ (fun e h => (legal e h).2.1)
      spoke₁ (by simp) (fun e lt hm ht _ => local₁ e lt hm ht)
    have same : (M.filter (fun _ => true)).length = M.length := List.length_filter_eq_length_iff.mpr (by simp)
    rwa [same]
  · exact .inr (.inr (family_lift G family x M pay N₂ (fun e h => (legal e h).2.1)
      spoke₂ charged local₂ two))

/-- At the root, a cover of the triangles missed by the fixed core completes
that core to a cover of the whole split graph. -/
theorem elimination_bound_root (G : FinGraph n) (split : G.IsSplitCliqueAtMost k)
    (core : List (Edge n)) (valid : ∀ e ∈ core, G.adj e.1 e.2 = true)
    (win : EliminationBound G (fun t => ∀ e ∈ core, ¬HitsTri e t)
      (chooseTwo k) 0 0 core.length) (hv : G.TriPackingAtMost v) :
    G.HasTriCoverAtMost (2*v) := by
  have root := win _ hv
  simp only [Nat.zero_add] at root
  rcases root with high|⟨C,len,adj,hit⟩|⟨C,len,adj,hit⟩
  · obtain ⟨C,len,ok⟩ := split_clique_edge_cover G split
    exact ⟨C,Nat.le_trans len high,ok⟩
  · exact ⟨C,by omega,adj,fun t ht => hit t ht trivial⟩
  · refine ⟨core ++ C,by simpa using len,fun e he => (List.mem_append.mp he).elim (valid e) (adj e),?_⟩
    intro t ht
    by_cases found : ∃ e ∈ core, HitsTri e t
    · obtain ⟨e,he,hh⟩ := found
      exact ⟨e,List.mem_append_left _ he,hh⟩
    · obtain ⟨e,he,hh⟩ := hit t ht (fun e he hh => found ⟨e,he,hh⟩)
      exact ⟨e,List.mem_append_right _ he,hh⟩

/-- Immediate success at any depth once a packing pays for all original clique edges. -/
theorem elimination_saturated (G : FinGraph n) (family : Triangle n → Prop)
    (p : List (Triangle n)) (valid : ∀ t ∈ p, G.IsTri t) (dis : p.Pairwise TriEdgeDisjoint)
    (high : m ≤ 2*(packed+p.length)) : EliminationBound G family m packed first second := by
  intro v hv
  have := packing_length_le G p valid dis hv
  exact .inl (by omega)

/-- Terminal test after all active centers have been processed. No triangle of
the crossing family survives, and a clique cover completes the general cover. -/
theorem elimination_terminal (G : FinGraph n) (family : Triangle n → Prop)
    (empty : ∀ t, G.IsTri t → ¬family t) (p : List (Triangle n))
    (valid : ∀ t ∈ p, G.IsTri t) (dis : p.Pairwise TriEdgeDisjoint)
    (cover : G.HasTriCoverAtMost c)
    (cost : min (first+c) second ≤ 2*(packed+p.length)) :
    EliminationBound G family m packed first second := by
  intro v hv
  have := packing_length_le G p valid dis hv
  by_cases cheap : first+c ≤ 2*(packed+v)
  · obtain ⟨C,size,adj,hit⟩ := cover
    exact .inr (.inl ⟨C,by omega,adj,fun t ht _ => hit t ht⟩)
  · exact .inr (.inr ⟨[],by simp; omega,by simp,fun t ht hh => False.elim (empty t ht hh)⟩)

end TuzaSplit
