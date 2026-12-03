import WoodallConjecture.Targets
import WoodallConjecture.ArcList

namespace WoodallConjecture

/-- One side contains all tails and the other contains all heads. -/
def FinMultiDigraph.SourceSink {n m} (D : FinMultiDigraph n m) : Prop :=
  ∃ side : Fin n → Bool, ∀ a, side (D.src a) = true ∧ side (D.dst a) = false

open ArcList

private def left {n} (v : Fin n) := Fin.castAdd n v
private def right {n} (v : Fin n) := Fin.natAdd n v
private def external {n m} (D : FinMultiDigraph n m) (a : Fin m) : Edge (n+n) :=
  (left (D.src a), right (D.dst a))
private def tie {n} (v : Fin n) : Edge (n+n) := (left v, right v)
private def originals {n m} (D : FinMultiDigraph n m) := (List.finRange m).map (external D)
private def ties (n k : Nat) := (List.finRange n).flatMap (fun v => List.replicate k (tie v))
private def edges {n m} (D : FinMultiDigraph n m) (k : Nat) := originals D ++ ties n k

private theorem edge_cases {n m k} {D : FinMultiDigraph n m} {e} (h : e ∈ edges D k) :
    (∃ a, external D a = e) ∨ (∃ v, tie v = e) := by
  rcases List.mem_append.mp h with h | h
  · exact .inl ((List.mem_map.mp h).imp fun a ha => ha.2)
  · obtain ⟨v, _, hv⟩ := List.mem_flatMap.mp h
    exact .inr ⟨v, (List.eq_of_mem_replicate hv).symm⟩

private def liftShore {n} (S : Fin n → Bool) : Fin (n+n) → Bool :=
  Fin.addCases (motive := fun _ => Bool) S S

private theorem original_mem {n m} (D : FinMultiDigraph n m) (k) (a) :
    external D a ∈ edges D k := List.mem_append_left _ (List.mem_map.mpr ⟨a, List.mem_finRange _, rfl⟩)

private def originalIndex {n m} (D : FinMultiDigraph n m) (k) (a : Fin m) :
    Fin (edges D k).length := ⟨a.val, by simpa [edges, originals] using Nat.lt_add_right _ a.isLt⟩

private theorem original_get {n m} (D : FinMultiDigraph n m) (k) (a) :
    (edges D k)[(originalIndex D k a).val] = external D a := by
  simp [edges, originalIndex, originals]

private theorem block_sublist {α β} (f : α → List β) {v : α} {xs : List α} (hv : v ∈ xs) :
    (f v).Sublist (xs.flatMap f) := by
  obtain ⟨l, r, rfl⟩ := List.append_of_mem hv
  simp only [List.flatMap_append, List.flatMap_cons]
  exact (List.sublist_append_left ..).trans (List.sublist_append_right ..)

private theorem bipartite_min {n m} (D : FinMultiDigraph n m) {k} (hk : D.MinDicutAtLeast k) :
    (listed (edges D k)).MinDicutAtLeast k := by
  intro S cut
  rw [listed_size]
  by_cases hzero : k = 0
  · omega
  have noEnter (e) (he : e ∈ edges D k) : ¬ (S e.1 = false ∧ S e.2 = true) := by
    obtain ⟨i, rfl⟩ := index_of_mem he
    exact cut.2 i
  have tieMem (v : Fin n) : tie v ∈ edges D k := by
    apply List.mem_append_right
    exact List.mem_flatMap.mpr ⟨v, List.mem_finRange _, List.mem_replicate.mpr ⟨hzero, rfl⟩⟩
  by_cases split : ∃ v, S (left v) = true ∧ S (right v) = false
  · obtain ⟨v, hl, hr⟩ := split
    have inclusion : (List.replicate k (tie v)).Sublist (ties n k) := by
      exact block_sublist (fun w => List.replicate k (tie w)) (List.mem_finRange v)
    have bound := (inclusion.filter (leaves S)).length_le
    simp [leaves, tie, hl, hr] at bound
    simp [edges, List.countP_eq_length_filter]
    omega
  · have same (v : Fin n) : S (left v) = S (right v) := by
      have h := noEnter _ (tieMem v)
      simp [tie] at h
      cases hl : S (left v) <;> cases hr : S (right v) <;> simp_all
    let T := fun v => S (left v)
    have old : D.IsDicutSet T := by
      obtain ⟨i, hi, hj⟩ := cut.1
      change S ((edges D k)[i.val]).1 = true at hi
      change S ((edges D k)[i.val]).2 = false at hj
      constructor
      · rcases edge_cases (List.getElem_mem i.isLt) with ⟨a, e⟩ | ⟨v, e⟩
        · rw [← e] at hi hj
          exact ⟨a, hi, (same _).trans hj⟩
        · rw [← e] at hi hj
          change S (left v) = true at hi
          change S (right v) = false at hj
          rw [← same, hi] at hj
          contradiction
      · intro a ⟨ha, hb⟩
        exact noEnter _ (original_mem D k a) ⟨ha, (same _).symm.trans hb⟩
    have count : (originals D).countP (leaves S) = D.dicutSize T := by
      rw [originals, List.countP_map]
      simp [List.countP_eq_length_filter, leaves, external,
        FinMultiDigraph.dicutSize, T, Function.comp_def, ← same]
    have h := hk T old
    rw [edges, List.countP_append, count]
    omega

private theorem bipartite_back {n m k r} (D : FinMultiDigraph n m)
    (packed : (listed (edges D k)).HasDisjointDijoins r) : D.HasDisjointDijoins r := by
  obtain ⟨J, hit, disj⟩ := packed
  refine ⟨fun i a => J i (originalIndex D k a), ?_, fun i j a => disj i j _⟩
  intro c S cut
  have lifted : (listed (edges D k)).IsDicutSet (liftShore S) := by
    constructor
    · obtain ⟨a, ha, hb⟩ := cut.1
      refine ⟨originalIndex D k a, ?_⟩
      simpa [listed, original_get, external, liftShore, left, right,
        Fin.addCases_left, Fin.addCases_right, -Fin.natAdd_eq_addNat] using And.intro ha hb
    · intro i
      change ¬ (liftShore S ((edges D k)[i.val]).1 = false ∧ _)
      rcases edge_cases (List.getElem_mem i.isLt) with ⟨a, e⟩ | ⟨v, e⟩
      · simpa [listed, ← e, external, liftShore, left, right, Fin.addCases_left,
          Fin.addCases_right, -Fin.natAdd_eq_addNat] using cut.2 a
      · simp [listed, ← e, tie, liftShore, left, right, Fin.addCases_left, Fin.addCases_right, -Fin.natAdd_eq_addNat]
  obtain ⟨i, hi, hs, ht⟩ := hit c _ lifted
  change liftShore S ((edges D k)[i.val]).1 = true at hs
  change liftShore S ((edges D k)[i.val]).2 = false at ht
  by_cases h : i.val < m
  · let a : Fin m := ⟨i.val, h⟩
    have he : originalIndex D k a = i := Fin.ext rfl
    rw [← he, original_get] at hs ht
    exact ⟨a, by simpa only [he] using hi, by simpa [external, liftShore, left, Fin.addCases_left] using hs,
      by simpa [external, liftShore, right, Fin.addCases_right, -Fin.natAdd_eq_addNat] using ht⟩
  · have hm : (originals D).length ≤ i.val := by simpa [originals] using Nat.le_of_not_gt h
    have htie : (edges D k)[i.val] ∈ ties n k := by
      simp only [edges, List.getElem_append_right hm]
      apply List.getElem_mem
    obtain ⟨v, _, hv⟩ := List.mem_flatMap.mp htie
    have e := List.eq_of_mem_replicate hv
    simp [e, tie, liftShore, left, right, Fin.addCases_left, Fin.addCases_right, -Fin.natAdd_eq_addNat] at hs ht
    simp_all

/-- It suffices to prove the packing implication on source-to-sink digraphs.
The threshold and the requested number of dijoins can be chosen independently. -/
theorem sourceSink_reduction (k r : Nat) :
    (∀ n m (D : FinMultiDigraph n m), D.MinDicutAtLeast k → D.HasDisjointDijoins r) ↔
    (∀ n m (D : FinMultiDigraph n m), D.SourceSink → D.MinDicutAtLeast k →
      D.HasDisjointDijoins r) := by
  refine ⟨fun h n m D _ => h n m D, ?_⟩
  intro h n m D hk
  apply bipartite_back D (k := k)
  apply h _ _ _ _ (bipartite_min D hk)
  refine ⟨Fin.addCases (motive := fun _ => Bool) (fun _ => true) (fun _ => false), ?_⟩
  intro i
  rcases edge_cases (List.getElem_mem i.isLt) with ⟨a, e⟩ | ⟨v, e⟩ <;>
    simp [listed, ← e, external, tie, left, right, Fin.addCases_left, Fin.addCases_right, -Fin.natAdd_eq_addNat]

end WoodallConjecture
