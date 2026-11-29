import AharoniBerger.Near
import AharoniBerger.Forcing

namespace AharoniBerger.Solution

private theorem selectSlots (pred : Fin m → Bool) (enough : k ≤ ((List.finRange m).filter pred).length) :
    ∃ sel : Fin k → Fin m, Function.Injective sel ∧ ∀ i, pred (sel i) = true := by
  let xs := (List.finRange m).filter pred
  have nd : xs.Nodup := (List.nodup_finRange m).filter _
  let sel (i : Fin k) := xs[i.val]'(Nat.lt_of_lt_of_le i.isLt enough)
  exact ⟨sel, fun i j h => Fin.ext (nd.getElem_inj.mp h),
    fun i => (List.mem_filter.mp (List.getElem_mem (l := xs) (n := i.val) (Nat.lt_of_lt_of_le i.isLt enough))).2⟩

private def subfamily (F : MatchingFamily n m L R) (col : Fin k → Fin n)
    (sel : Fin k → Fin s → Fin m) (inj : ∀ c, Function.Injective (sel c)) :
    MatchingFamily k s L R where
  edge c j := F.edge (col c) (sel c j)
  left_inj c _ _ hn := F.left_inj _ _ _ (fun h => hn (inj c h))
  right_inj c _ _ hn := F.right_inj _ _ _ (fun h => hn (inj c h))

/-- Complete an outside near-rainbow using a vertex-disjoint reserve on both shores. -/
theorem rainbow_of_reservoir (F : MatchingFamily n m L R) (d : Nat)
    (hd : n < (d+1)*(d+2)) (l : Fin L → Bool) (r : Fin R → Bool)
    (hout : ∀ c, n ≤ ((List.finRange m).filter (fun i =>
      !(l (F.edge c i).1) && !(r (F.edge c i).2))).length)
    (hin : ∀ c, 2*d+1 ≤ ((List.finRange m).filter (fun i =>
      l (F.edge c i).1 && r (F.edge c i).2)).length) : F.HasRainbowMatching := by
  classical
  have outSlots (c : Fin n) := selectSlots _ (hout c)
  let outer c := (outSlots c).choose
  let G := subfamily F id outer (fun c => (outSlots c).choose_spec.1)
  obtain ⟨col, pick, unique, outside⟩ := square_deficiency G d hd
  let used := (List.finRange (n-d)).map col
  let rest := (List.finRange n).filter (fun c => decide (c ∉ used))
  have rest_iff (c : Fin n) : c ∈ rest ↔ c ∉ used := by simp [rest]
  have nd : used.Nodup := List.pairwise_map.mpr <|
    (List.nodup_finRange _).imp (fun {i j} hn => unique i j hn)
  have allnd : (used ++ rest).Nodup := List.pairwise_append.mpr
    ⟨nd, (List.nodup_finRange n).filter _, fun _ hi _ hj he => (rest_iff _).mp hj (he ▸ hi)⟩
  have lengthBound := allnd.length_le_of_subset (l₂ := List.finRange n) (fun i _ => List.mem_finRange i)
  simp only [List.length_append, used, List.length_map, List.length_finRange] at lengthBound
  have insideSlots (c : Fin n) := selectSlots _ (hin c)
  let inner c := (insideSlots c).choose
  let H := subfamily F rest.get (fun j => inner (rest.get j))
    (fun j => (insideSlots (rest.get j)).choose_spec.1)
  obtain ⟨sel, inside⟩ := ab_greedy (n := rest.length) (m := 2*d+1) (by omega) _ _ H
  let tag : Fin (n-d) ⊕ Fin rest.length → Fin n := Sum.elim col rest.get
  let slot : Fin (n-d) ⊕ Fin rest.length → Fin m := Sum.elim
    (fun i => outer (col i) (pick i)) (fun j => inner (rest.get j) (sel j))
  have covers (c : Fin n) : ∃ t, tag t = c := by
    by_cases h : c ∈ used
    · obtain ⟨i, _, hi⟩ := List.mem_map.mp h
      exact ⟨.inl i, hi⟩
    · obtain ⟨j, hj⟩ := List.mem_iff_get.mp ((rest_iff c).mpr h)
      exact ⟨.inr j, hj⟩
  have cross (i : Fin (n-d)) (j : Fin rest.length) :
      (F.edge (tag (.inl i)) (slot (.inl i))).1 ≠ (F.edge (tag (.inr j)) (slot (.inr j))).1 ∧
      (F.edge (tag (.inl i)) (slot (.inl i))).2 ≠ (F.edge (tag (.inr j)) (slot (.inr j))).2 := by
    have ho := (outSlots (col i)).choose_spec.2 (pick i)
    have hi := (insideSlots (rest.get j)).choose_spec.2 (sel j)
    change (!(l (F.edge (col i) (outer (col i) (pick i))).1) &&
      !(r (F.edge (col i) (outer (col i) (pick i))).2)) = true at ho
    change (l (F.edge (rest.get j) (inner (rest.get j) (sel j))).1 &&
      r (F.edge (rest.get j) (inner (rest.get j) (sel j))).2) = true at hi
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at ho hi
    exact ⟨fun h => Bool.false_ne_true (ho.1.symm.trans ((congrArg l h).trans hi.1)),
      fun h => Bool.false_ne_true (ho.2.symm.trans ((congrArg r h).trans hi.2))⟩
  have valid (s t : Fin (n-d) ⊕ Fin rest.length) (hne : tag s ≠ tag t) :
      (F.edge (tag s) (slot s)).1 ≠ (F.edge (tag t) (slot t)).1 ∧
      (F.edge (tag s) (slot s)).2 ≠ (F.edge (tag t) (slot t)).2 := by
    cases s with
    | inl i =>
      cases t with
      | inl j => exact outside i j (fun eq => hne (congrArg col eq))
      | inr j => exact cross i j
    | inr i =>
      cases t with
      | inl j => exact ⟨(cross j i).1.symm, (cross j i).2.symm⟩
      | inr j => exact inside i j (fun eq => hne (congrArg rest.get eq))
  refine ⟨fun c => slot (covers c).choose, fun c b hn => ?_⟩
  have h := valid (covers c).choose (covers b).choose (by simpa only [(covers c).choose_spec,
    (covers b).choose_spec] using hn)
  simpa only [(covers c).choose_spec, (covers b).choose_spec] using h

end AharoniBerger.Solution
