import TuzaSplit.Duality

namespace TuzaSplit

namespace PathExample

private def up (a b : Nat) : Bool :=
  a < 8 && (b < 8 || a == (b-8)/16 || a == (b-8)/16 + 1)

/-- The 8-clique and sixteen independent copies of each of its seven path pairs. -/
def graph : FinGraph 120 where
  adj a b := if a < b then up a.val b.val else if b < a then up b.val a.val else false
  loopless := by simp
  symm := by
    intro a b
    rcases Nat.lt_trichotomy a.val b.val with h|h|h
    · have ab : a < b := h
      have ba : ¬ b < a := by omega
      simp [ab,ba]
    · obtain rfl := Fin.ext h
      rfl
    · have ba : b < a := h
      have ab : ¬ a < b := by omega
      simp [ab,ba]

private theorem adj_up {a b : Fin 120} (lt : a.val < b.val) :
    graph.adj a b = up a.val b.val := by simp [graph,show a < b from lt]

theorem split : graph.IsSplit := by
  refine ⟨fun v => decide (v.val < 8), ?_, ?_⟩
  · intro u v ne hu hv
    simp only [decide_eq_true_eq] at hu hv
    dsimp [graph]
    split
    · simp [up,hu,hv]
    split
    · simp [up,hu,hv]
    exact False.elim (ne (Fin.ext (by omega)))
  · intro u v hu hv
    simp only [decide_eq_false_iff_not] at hu hv
    dsimp [graph]
    split <;> simp [up,hu,hv]

private def pathEdges : List (Edge 120) := [(0,1),(1,2),(2,3),(3,4),(4,5),(5,6),(6,7)]
private def cover : List (Edge 120) := pathEdges ++ [(0,2),(0,3),(1,3),(4,6),(4,7),(5,7)]
private def pack : List (Triangle 120) := [(0,1,8),(1,2,24),(2,3,40),(3,4,56),
  (4,5,72),(5,6,88),(6,7,104),(0,2,5),(0,3,7),(0,4,6),(1,3,6),(1,5,7),(2,4,7)]

private def embed (i : Fin 8) : Fin 120 := ⟨i.val,by omega⟩

private theorem internal : ∀ a b c : Fin 8, a < b → b < c →
    (embed a,embed b) ∈ cover ∨ (embed a,embed c) ∈ cover ∨ (embed b,embed c) ∈ cover := by decide

private theorem consecutive : ∀ a b : Fin 8, b.val = a.val + 1 → (embed a,embed b) ∈ cover := by decide

theorem cover_thirteen : graph.HasTriCoverAtMost 13 := by
  refine ⟨cover,by decide,?_,?_⟩
  · have h : cover.all (fun e => graph.adj e.1 e.2) = true := by decide
    exact List.all_eq_true.mp h
  · intro ⟨a,b,c⟩ ht
    have ⟨ab,bc,hadj,hbc,hac⟩ := ht
    change a.val < b.val at ab
    change b.val < c.val at bc
    change graph.adj b c = true at hbc
    change graph.adj a c = true at hac
    rw [adj_up bc] at hbc
    rw [adj_up (Nat.lt_trans ab bc)] at hac
    simp only [up,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at hac hbc
    have ha : a.val < 8 := hac.1
    have hb : b.val < 8 := hbc.1
    by_cases hc : c.val < 8
    · rcases internal ⟨a.val,ha⟩ ⟨b.val,hb⟩ ⟨c.val,hc⟩ ab bc with h|h|h
      · exact ⟨(a,b),h,.inl (by simp [triEdges])⟩
      · exact ⟨(a,c),h,.inl (by simp [triEdges])⟩
      · exact ⟨(b,c),h,.inl (by simp [triEdges])⟩
    · have h₁ := hac.2; have h₂ := hbc.2
      have eq : b.val = a.val+1 := by grind
      exact ⟨(a,b), consecutive ⟨a.val,ha⟩ ⟨b.val,hb⟩ eq, .inl (by simp [triEdges])⟩

private instance (t u : Triangle 120) : Decidable (TriEdgeDisjoint t u) :=
  inferInstanceAs (Decidable (∀ e ∈ triEdges t, e ∉ triEdges u))

private theorem valid : ∀ t ∈ pack, graph.IsTri t := by
  have h : pack.all (fun t => decide (t.1.val < t.2.1.val ∧ t.2.1.val < t.2.2.val) &&
      graph.adj t.1 t.2.1 && graph.adj t.2.1 t.2.2 && graph.adj t.1 t.2.2) = true := by decide
  intro t ht
  have hh := List.all_eq_true.mp h t ht
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hh
  exact ⟨hh.1.1.1.1,hh.1.1.1.2,hh.1.1.2,hh.1.2,hh.2⟩

theorem exact_numbers : graph.TriPackingAtMost 13 ∧ ¬graph.TriPackingAtMost 12 ∧
    graph.HasTriCoverAtMost 13 ∧ ¬graph.HasTriCoverAtMost 12 := by
  have dis : pack.Pairwise TriEdgeDisjoint := by decide
  exact ⟨packing_at_most_of_cover graph cover_thirteen,
    fun h => (by decide : ¬pack.length ≤ 12) (packing_length_le graph pack valid dis h),
    cover_thirteen,
    fun h => (by decide : ¬pack.length ≤ 12) (packing_le_cover graph pack valid dis h)⟩

/-- Each bit gives a clique vertex's side. Each split path pair costs sixteen spokes. -/
def cutCost (mask : Fin 256) : Nat :=
  let same (a b : Nat) := mask.val.testBit a == mask.val.testBit b
  let internal := ((List.range 8).flatMap fun b =>
    (List.range b).filter fun a => same a b).length
  internal + 16 * ((List.range 7).filter fun a => !same a (a+1)).length

set_option maxRecDepth 10000 in
theorem best_cut : cutCost 0 = 28 ∧ ∀ mask : Fin 256, 28 ≤ cutCost mask := by decide

end PathExample
end TuzaSplit
