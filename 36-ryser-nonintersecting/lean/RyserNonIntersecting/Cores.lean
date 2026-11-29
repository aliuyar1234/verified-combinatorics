import RyserNonIntersecting.Residual

namespace RyserNonIntersecting
open PartiteHypergraph

/-- The core edge sets are represented by lists of indices into H. -/
structure SeparatedCores (H : PartiteHypergraph r m) (k : Nat) where
  rows : Fin k → List (Fin m)
  separate : ∀ i j, i ≠ j → ∀ a ∈ rows i, ∀ b ∈ rows j, ¬H.EdgesIntersect a b
  large : ∀ i, ¬(H.subgraph (rows i)).HasTransversalAtMost (r-2)

namespace SeparatedCores

private def used {H : PartiteHypergraph r m} (C : SeparatedCores H k) (i : Fin k)
    (p : Fin r) (v : Nat) := ∃ a ∈ C.rows i, H.edge a p = v

private def dominates {H : PartiteHypergraph r m} (C : SeparatedCores H k) (i : Fin k)
    (e : Fin m) := ∀ a ∈ C.rows i, H.EdgesIntersect e a

private theorem someCore {H : PartiteHypergraph r m} (C : SeparatedCores H k)
    (hm : H.MatchingAtMost k) (e : Fin m) : ∃ i, C.dominates i e := by
  classical
  apply Classical.byContradiction
  intro no
  have ex (i) : ∃ a ∈ C.rows i, ¬H.EdgesIntersect e a := by
    apply Classical.byContradiction
    intro all
    exact no ⟨i,fun a ha => Classical.byContradiction fun h => all ⟨a,ha,h⟩⟩
  let f (i) := (ex i).choose
  apply hm
  refine ⟨Fin.cases e f,?_⟩
  intro i j
  refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j
  · simp
  · intro _ h; exact (ex b).choose_spec.2 h
  · intro _ ⟨p,h⟩; exact (ex a).choose_spec.2 ⟨p,h.symm⟩
  · intro ne
    exact C.separate a b (fun h => ne (congrArg Fin.succ h)) _ (ex a).choose_spec.1 _ (ex b).choose_spec.1

private theorem oneOutside {H : PartiteHypergraph r m} (C : SeparatedCores H k)
    {i : Fin k} {e : Fin m} (h : C.dominates i e) (p q : Fin r)
    (hp : ¬C.used i p (H.edge e p)) (hq : ¬C.used i q (H.edge e q)) : p = q := by
  classical
  apply Classical.byContradiction
  intro ne
  let parts := ((List.finRange r).erase p).erase q
  have hq' : q ∈ (List.finRange r).erase p := (List.mem_erase_of_ne (Ne.symm ne)).2 (List.mem_finRange q)
  apply C.large i
  refine ⟨parts.map (fun t => (t,H.edge e t)),by
    simp [parts,List.length_erase_of_mem hq',List.length_erase_of_mem (List.mem_finRange p)] <;> omega,?_⟩
  intro j
  have mem : (C.rows i)[j.val] ∈ C.rows i := List.getElem_mem ..
  obtain ⟨s,eq⟩ := h _ mem
  have present : C.used i s (H.edge e s) := ⟨_,mem,eq.symm⟩
  have sp : s ≠ p := fun same => hp (same ▸ present)
  have sq : s ≠ q := fun same => hq (same ▸ present)
  exact ⟨_,List.mem_map_of_mem ((List.mem_erase_of_ne sq).2
    ((List.mem_erase_of_ne sp).2 (List.mem_finRange s))),eq.symm⟩

private theorem escapePair {H : PartiteHypergraph r m} (C : SeparatedCores H k) (hr : 4 ≤ r)
    {i b : Fin k} (ne : i ≠ b) {e f : Fin m} (he : C.dominates i e) (hf : C.dominates i f) :
    ∃ a ∈ C.rows b, ¬H.EdgesIntersect e a ∧ ¬H.EdgesIntersect f a := by
  classical
  have outside (s v) (h : C.used b s v) : ¬C.used i s v := by
    obtain ⟨y,hy,ey⟩ := h
    rintro ⟨x,hx,ex⟩
    exact C.separate i b ne x hx y hy ⟨s,ex.trans ey.symm⟩
  have pick (g : Fin m) (hg : C.dominates i g) :
      ∃ p : Fin r, ∀ s, C.used b s (H.edge g s) → s = p := by
    by_cases ex : ∃ s, C.used b s (H.edge g s)
    · obtain ⟨p,hp⟩ := ex
      exact ⟨p,fun s hs => C.oneOutside hg s p (outside _ _ hs) (outside _ _ hp)⟩
    · exact ⟨⟨0,by omega⟩,fun s hs => False.elim (ex ⟨s,hs⟩)⟩
  obtain ⟨p,pe⟩ := pick e he
  obtain ⟨q,pf⟩ := pick f hf
  obtain ⟨j,miss⟩ := avoidingEdge (C.large b) [(p,H.edge e p),(q,H.edge f q)] (by simp; omega)
  have mem : (C.rows b)[j.val] ∈ C.rows b := List.getElem_mem ..
  refine ⟨_,mem,?_,?_⟩
  · rintro ⟨s,eq⟩
    obtain rfl := pe s ⟨_,mem,eq.symm⟩
    exact miss (s,H.edge e s) (by simp) eq.symm
  · rintro ⟨s,eq⟩
    obtain rfl := pf s ⟨_,mem,eq.symm⟩
    exact miss (s,H.edge f s) (by simp) eq.symm

private theorem intersectClass {H : PartiteHypergraph r m} (C : SeparatedCores H k)
    (hr : 4 ≤ r) (hm : H.MatchingAtMost k) {i : Fin k} {e f : Fin m}
    (he : C.dominates i e) (hf : C.dominates i f) : H.EdgesIntersect e f := by
  classical
  apply Classical.byContradiction
  intro disj
  let ex (j : Fin k) (h : j ≠ i) := C.escapePair hr h.symm he hf
  let g (j : Fin k) := if h : j = i then f else (ex j h).choose
  have spec (j) (h : j ≠ i) : g j ∈ C.rows j ∧ ¬H.EdgesIntersect e (g j) ∧ ¬H.EdgesIntersect f (g j) := by
    simpa [g,h] using (ex j h).choose_spec
  have eg (j) : ¬H.EdgesIntersect e (g j) := by
    by_cases h : j = i
    · simpa [g,h] using disj
    · exact (spec j h).2.1
  apply hm
  refine ⟨Fin.cases e g,?_⟩
  intro x y
  refine Fin.cases ?_ (fun a => ?_) x <;> refine Fin.cases ?_ (fun b => ?_) y
  · simp
  · intro _; exact eg _
  · intro _ ⟨p,eq⟩; exact eg a ⟨p,eq.symm⟩
  · intro nes hh
    have ab : a ≠ b := fun h => nes (congrArg Fin.succ h)
    by_cases ai : a = i
    · have bi : b ≠ i := fun h => ab (ai.trans h.symm)
      exact (spec b bi).2.2 (by simpa [g,ai] using hh)
    by_cases bi : b = i
    · obtain ⟨p,eq⟩ := hh
      exact (spec a ai).2.2 ⟨p,by simpa [g,bi] using eq.symm⟩
    exact C.separate a b ab _ (spec a ai).1 _ (spec b bi).1 hh

/-- At rank at least four these cores force the entire edge set to be a union
of k intersecting families. Applying an intersecting calibration gives the cover. -/
theorem cover {H : PartiteHypergraph r m} (C : SeparatedCores H k)
    (hr : 4 ≤ r) (hm : H.MatchingAtMost k)
    (cal : ∀ n (G : PartiteHypergraph r n), G.IsIntersecting → G.HasTransversalAtMost t) :
    H.HasTransversalAtMost (k*t) := by
  classical
  let L (i) := (List.finRange m).filter (fun a => decide (C.dominates i a))
  have mem (a i) : a ∈ L i ↔ C.dominates i a := by simp [L,List.mem_finRange]
  have hi (i) : (H.subgraph (L i)).IsIntersecting := fun a b => C.intersectClass hr hm
    ((mem _ i).1 (List.getElem_mem ..)) ((mem _ i).1 (List.getElem_mem ..))
  let Q (i) := (cal _ _ (hi i)).choose
  have spec (i) := (cal _ _ (hi i)).choose_spec
  have size (I : List (Fin k)) : (I.flatMap Q).length ≤ I.length*t := by
    induction I with
    | nil => simp
    | cons i I ih =>
      have le : (Q i).length ≤ t := (spec i).1
      simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
      omega
  refine ⟨(List.finRange k).flatMap Q,by simpa using size (List.finRange k),fun a => ?_⟩
  obtain ⟨i,dom⟩ := C.someCore hm a
  obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp ((mem a i).2 dom)
  obtain ⟨p,hp,hit⟩ := (spec i).2 ⟨j,hj⟩
  exact ⟨p,List.mem_flatMap.mpr ⟨i,List.mem_finRange _,hp⟩,by simpa [subgraph,eq] using hit⟩

end SeparatedCores
end RyserNonIntersecting
