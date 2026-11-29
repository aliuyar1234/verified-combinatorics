import TuzaSplit.Covers

namespace TuzaSplit

abbrev Triangle (n : Nat) := Fin n × Fin n × Fin n
abbrev Edge (n : Nat) := Fin n × Fin n

private theorem disjoint_symm {a b : Triangle n} (h : TriEdgeDisjoint a b) :
    TriEdgeDisjoint b a := fun e he he' => h e he' he

/-- Convert an explicit packing to a lower bound against the frozen definition. -/
theorem packing_length_le (G : FinGraph n) (s : List (Triangle n))
    (hs : ∀ t ∈ s, G.IsTri t) (hp : s.Pairwise TriEdgeDisjoint)
    (h : G.TriPackingAtMost v) : s.length ≤ v := by
  apply Classical.byContradiction
  intro hn
  apply h
  let f (i : Fin (v+1)) := s[i.val]'(by omega)
  refine ⟨f, fun i => hs _ (List.getElem_mem ..), ?_⟩
  intro i j ne
  have hij : i.val ≠ j.val := fun eq => ne (Fin.ext eq)
  rcases Nat.lt_or_gt_of_ne hij with lt|gt
  · exact List.pairwise_iff_getElem.mp hp _ _ (by omega) (by omega) lt
  · exact disjoint_symm (List.pairwise_iff_getElem.mp hp _ _ (by omega) (by omega) gt)

private theorem maximal (ts : List (Triangle n)) : ∃ ps : List (Triangle n),
    (∀ t ∈ ps, t ∈ ts) ∧ ps.Pairwise TriEdgeDisjoint ∧
    ∀ t ∈ ts, ∃ p ∈ ps, ¬TriEdgeDisjoint p t := by
  induction ts with
  | nil => exact ⟨[], by simp, by simp, by simp⟩
  | cons t ts ih =>
    obtain ⟨ps, hsub, hp, hm⟩ := ih
    by_cases h : ∃ p ∈ ps, ¬TriEdgeDisjoint p t
    · exact ⟨ps, fun a ha => List.mem_cons_of_mem _ (hsub a ha), hp,
        fun a ha => (List.mem_cons.mp ha).elim (fun e => e ▸ h) (hm a)⟩
    · refine ⟨t :: ps, ?_, List.pairwise_cons.mpr ⟨?_, hp⟩, ?_⟩
      · intro a ha
        exact (List.mem_cons.mp ha).elim (fun e => List.mem_cons.mpr (.inl e))
          (fun ha => List.mem_cons_of_mem _ (hsub _ ha))
      · intro a ha
        apply Classical.byContradiction
        exact fun hn => h ⟨a, ha, fun ht => hn (disjoint_symm ht)⟩
      · intro a ha
        rcases List.mem_cons.mp ha with rfl|ha
        · exact ⟨_, List.mem_cons_self, fun h => h (a.1,a.2.1) (by simp [triEdges]) (by simp [triEdges])⟩
        obtain ⟨p, hmem, hn⟩ := hm _ ha
        exact ⟨p, List.mem_cons_of_mem _ hmem, hn⟩

private def triples (n : Nat) : List (Triangle n) :=
  (List.finRange n).flatMap fun a => (List.finRange n).flatMap fun b =>
    (List.finRange n).map fun c => (a,b,c)

private theorem mem_triples (t : Triangle n) : t ∈ triples n := by
  obtain ⟨a,b,c⟩ := t
  exact List.mem_flatMap.mpr ⟨a, List.mem_finRange a, List.mem_flatMap.mpr
    ⟨b, List.mem_finRange b, List.mem_map.mpr ⟨c, List.mem_finRange c, rfl⟩⟩⟩

private theorem edge_adj (G : FinGraph n) {t : Triangle n} (ht : G.IsTri t)
    {e : Edge n} (he : e ∈ triEdges t) : G.adj e.1 e.2 = true := by
  simp only [triEdges, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl|rfl|rfl
  · exact ht.2.2.1
  · exact ht.2.2.2.2
  · exact ht.2.2.2.1

private theorem common_edge {p t : Triangle n} (hn : ¬TriEdgeDisjoint p t) :
    ∃ e ∈ triEdges p, e ∈ triEdges t := by
  exact Classical.byContradiction fun h => hn (fun e he ht => h ⟨e,he,ht⟩)

private theorem three_edges (s : List (Triangle n)) :
    (s.flatMap triEdges).length = 3 * s.length := by
  induction s with
  | nil => rfl
  | cons t s ih => simp [List.flatMap_cons, ih, triEdges, Nat.mul_succ]

/-- A triangle with a base edge shared by every triangle that conflicts with it. -/
def HasBookBase (G : FinGraph n) (t : Triangle n) : Prop :=
  ∃ e ∈ triEdges t, ∀ u, G.IsTri u → ¬TriEdgeDisjoint t u → e ∈ triEdges u

/-- Extend a core cover to a Tuza cover if every triangle it misses has a
book base and the core cover uses at most (3v+2)/2 edges. -/
theorem cover_of_book_extension (G : FinGraph n) (v : Nat) (hv : G.TriPackingAtMost v)
    (core : List (Edge n)) (hc : ∀ e ∈ core, G.adj e.1 e.2 = true)
    (hcost : 2 * core.length ≤ 3 * v + 2)
    (hbook : ∀ t, G.IsTri t → (∃ e ∈ core, HitsTri e t) ∨ HasBookBase G t) :
    G.HasTriCoverAtMost (2*v) := by
  classical
  let books := (triples n).filter (fun t => decide (G.IsTri t ∧ HasBookBase G t))
  have hb t : t ∈ books ↔ G.IsTri t ∧ HasBookBase G t := by simp [books, mem_triples]
  obtain ⟨b, hbs, hbp, hbm⟩ := maximal books
  have valid t (ht : t ∈ b) := (hb t).mp (hbs t ht)
  let base (t : Triangle n) := if h : HasBookBase G t then h.choose else (t.1,t.2.1)
  have spec t (ht : t ∈ b) : base t ∈ triEdges t ∧
      ∀ u, G.IsTri u → ¬TriEdgeDisjoint t u → base t ∈ triEdges u := by
    simpa [base, (valid t ht).2] using (valid t ht).2.choose_spec
  let rest := (triples n).filter (fun t => decide (G.IsTri t ∧ ∀ p ∈ b, TriEdgeDisjoint p t))
  have hr t : t ∈ rest ↔ G.IsTri t ∧ ∀ p ∈ b, TriEdgeDisjoint p t := by simp [rest, mem_triples]
  obtain ⟨q, hqs, hqp, hqm⟩ := maximal rest
  have good t (ht : t ∈ q) := (hr t).mp (hqs t ht)
  have size := packing_length_le G (b ++ q)
    (fun t ht => (List.mem_append.mp ht).elim (fun hb => (valid t hb).1)
      (fun hq => (good t hq).1))
    (List.pairwise_append.mpr ⟨hbp, hqp, fun p hp t ht => (good t ht).2 p hp⟩) hv
  simp only [List.length_append] at size
  let bases := b.map base
  let extra := if core.length ≤ 3*q.length then core else q.flatMap triEdges
  have hex t (ht : t ∈ rest) : ∃ e ∈ extra, HitsTri e t := by
    dsimp [extra]
    split
    · rcases hbook t ((hr t).mp ht).1 with hit|book
      · exact hit
      obtain ⟨p,hp,hn⟩ := hbm t ((hb t).mpr ⟨((hr t).mp ht).1,book⟩)
      exact False.elim (hn (((hr t).mp ht).2 p hp))
    · obtain ⟨p,hp,hn⟩ := hqm t ht
      obtain ⟨e, he, he'⟩ := common_edge hn
      exact ⟨e, List.mem_flatMap.mpr ⟨p,hp,he⟩, .inl he'⟩
  refine ⟨bases ++ extra, ?_, ?_, ?_⟩
  · simp only [List.length_append, bases, List.length_map, extra]
    split <;> try rw [three_edges]
    all_goals omega
  · intro e he
    rcases List.mem_append.mp he with hb|he
    · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hb
      exact edge_adj G (valid p hp).1 (spec p hp).1
    · dsimp [extra] at he
      split at he
      · exact hc e he
      · obtain ⟨p,hp,he⟩ := List.mem_flatMap.mp he
        exact edge_adj G (good p hp).1 he
  · intro t ht
    by_cases h : ∀ p ∈ b, TriEdgeDisjoint p t
    · obtain ⟨e,he,hit⟩ := hex t ((hr t).mpr ⟨ht,h⟩)
      exact ⟨e,List.mem_append_right _ he,hit⟩
    · simp only [Classical.not_forall] at h
      obtain ⟨p,hp,hn⟩ := h
      exact ⟨base p, List.mem_append_left _ (List.mem_map.mpr ⟨p,hp,rfl⟩),
        .inl ((spec p hp).2 t ht hn)⟩

end TuzaSplit
