import RyserNonIntersecting.White

namespace RyserNonIntersecting
open PartiteHypergraph

/-- Branch on the vertex of the first uncovered row that a cover must use. -/
private def coverSearch (H : PartiteHypergraph r m) : Nat → List (Fin m) → Bool
  | _, [] => true
  | 0, _ :: _ => false
  | t+1, a :: as => (List.finRange r).any fun i =>
      coverSearch H t (as.filter fun b => H.edge b i != H.edge a i)

private theorem coverSearch_complete (H : PartiteHypergraph r m) (t) (as : List (Fin m))
    (S : List (Fin r × Nat)) (len : S.length ≤ t)
    (hit : ∀ a ∈ as, ∃ p ∈ S, H.edge a p.1 = p.2) : coverSearch H t as = true := by
  induction t generalizing as S with
  | zero =>
    have : S = [] := List.length_eq_zero_iff.mp (by omega)
    subst S
    cases as with
    | nil => rfl
    | cons a as => simpa using hit a List.mem_cons_self
  | succ t ih =>
    cases as with
    | nil => rfl
    | cons a as =>
      obtain ⟨p,hp,eq⟩ := hit a List.mem_cons_self
      apply List.any_eq_true.mpr
      refine ⟨p.1,List.mem_finRange _,ih _ (S.erase p) ?_ ?_⟩
      · have := List.length_erase_of_mem hp
        have := List.length_pos_of_mem hp
        omega
      · intro b hb
        obtain ⟨hb,ne⟩ := List.mem_filter.mp hb
        obtain ⟨q,hq,h⟩ := hit b (List.mem_cons_of_mem _ hb)
        have diff : q ≠ p := by
          rintro rfl
          simp [eq,h] at ne
        exact ⟨q,(List.mem_erase_of_ne diff).mpr hq,h⟩

namespace ProjectionFive

/-- First five rows are the specified projected matching. -/
def exampleFamily : PartiteHypergraph 5 13 :=
  ⟨fun a i => (#[
    #[0,0,0,2,0], #[1,1,1,2,0], #[2,2,2,0,0], #[3,3,2,1,0],
    #[4,4,2,2,1], #[0,2,1,1,1], #[2,3,1,2,2], #[0,1,2,0,2],
    #[1,3,0,0,1], #[0,4,1,0,0], #[0,3,2,2,3], #[0,3,2,3,0],
    #[0,3,3,2,0]][a.val]!)[i.val]!⟩

theorem counterexample : exampleFamily.IsIntersecting ∧
    (∃ f : Fin 5 → Fin 13, exampleFamily.ProjectedMatching 0 1 f) ∧
    ¬exampleFamily.HasTransversalAtMost 3 := by
  constructor
  · unfold IsIntersecting EdgesIntersect
    decide +kernel
  constructor
  · refine ⟨fun i => ⟨i.val,by omega⟩,?_⟩
    unfold ProjectedMatching
    decide +kernel
  · rintro ⟨S,hs,hit⟩
    have yes := coverSearch_complete exampleFamily 3 (List.finRange 13) S hs (fun a _ => hit a)
    have no : coverSearch exampleFamily 3 (List.finRange 13) = false := by decide +kernel
    simp_all

/-- The projected matching and complementary matching data alone cannot force
even five residual rows. The first nine rows share a vertex in part four;
the last five avoid it and are disjoint on all three trailing parts. -/
def incidenceFamily : PartiteHypergraph 5 14 :=
  ⟨fun a i => (#[
    #[0,0,5,5,0], #[1,1,0,1,0], #[2,2,1,2,0], #[3,3,2,3,0], #[4,4,3,4,0],
    #[5,5,4,0,0], #[6,6,0,1,0], #[7,7,2,3,0], #[8,8,4,0,0],
    #[0,2,0,0,1], #[0,3,1,1,2], #[0,1,2,2,3], #[0,1,3,3,4],
    #[0,1,4,4,5]][a.val]!)[i.val]!⟩

private def disjointFrom (e : Fin 14) :=
  (List.finRange 14).filter fun a => (List.finRange 5).all fun i =>
    incidenceFamily.edge a i != incidenceFamily.edge e i

theorem incidence_obstruction :
    incidenceFamily.MatchingAtMost 2 ∧
    (∃ f : Fin 9 → Fin 14, incidenceFamily.ProjectedMatching 0 1 f ∧
      ∀ i, incidenceFamily.edge (f i) 4 = 0) ∧
    (∃ g : Fin 5 → Fin 14, (∀ i, incidenceFamily.edge (g i) 4 ≠ 0) ∧
      ∀ p : Fin 5, 2 ≤ p.val → ∀ i j, incidenceFamily.edge (g i) p = incidenceFamily.edge (g j) p → i = j) ∧
    ∀ e, (incidenceFamily.disjointRows e).length ≤ 4 := by
  constructor
  · intro ⟨f,hm⟩
    have test : ∀ a b c, incidenceFamily.EdgesIntersect a b ∨
        incidenceFamily.EdgesIntersect a c ∨ incidenceFamily.EdgesIntersect b c := by
      unfold EdgesIntersect; decide +kernel
    rcases test (f 0) (f 1) (f 2) with h|h|h
    · exact hm 0 1 (by decide) h
    · exact hm 0 2 (by decide) h
    · exact hm 1 2 (by decide) h
  constructor
  · refine ⟨fun i => ⟨i.val,by omega⟩,?_⟩
    unfold ProjectedMatching; decide +kernel
  constructor
  · refine ⟨fun i => ⟨i.val+9,by omega⟩,?_⟩
    decide +kernel
  · have check : ∀ e, (disjointFrom e).length ≤ 4 := by decide +kernel
    intro e
    have eq : incidenceFamily.disjointRows e = disjointFrom e := by
      classical
      apply List.filter_congr
      intro a _
      apply Bool.eq_iff_iff.mpr
      simp [EdgesIntersect]
    simpa [eq] using check e

/-- Six projected rows in an intersecting family that still needs four vertices to cover. -/
def sixRowExample : PartiteHypergraph 5 16 :=
  ⟨fun a i => (#[
    #[0,0,0,0,0], #[1,1,0,0,0], #[2,2,0,0,1], #[3,3,0,0,1],
    #[4,4,0,1,0], #[5,5,1,0,0], #[1,0,1,1,1], #[3,2,2,1,0],
    #[3,2,1,2,0], #[4,2,1,0,2], #[5,2,0,2,1], #[4,2,2,0,1],
    #[5,2,0,1,2], #[5,0,3,0,0], #[4,0,0,3,0], #[3,0,0,0,3]][a.val]!)[i.val]!⟩

theorem six_projected_tight : sixRowExample.IsIntersecting ∧
    (∃ f : Fin 6 → Fin 16, sixRowExample.ProjectedMatching 0 1 f) ∧
    sixRowExample.HasTransversalAtMost 4 ∧ ¬sixRowExample.HasTransversalAtMost 3 := by
  refine ⟨?_, ⟨fun i => ⟨i.val,by omega⟩,?_⟩, ?_, ?_⟩
  · unfold IsIntersecting EdgesIntersect
    decide +kernel
  · unfold ProjectedMatching
    decide +kernel
  · refine ⟨[(2,0),(2,1),(1,2),(0,5)],by decide,?_⟩
    decide +kernel
  · rintro ⟨S,hs,hit⟩
    have yes := coverSearch_complete sixRowExample 3 (List.finRange 16) S hs (fun a _ => hit a)
    have no : coverSearch sixRowExample 3 (List.finRange 16) = false := by decide +kernel
    simp_all

end ProjectionFive
end RyserNonIntersecting
