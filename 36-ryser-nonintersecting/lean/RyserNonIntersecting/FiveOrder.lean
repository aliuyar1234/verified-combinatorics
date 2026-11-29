import RyserNonIntersecting.FiveIncidence
import RyserNonIntersecting.FiveMinimum

namespace RyserNonIntersecting.FiveOrder
open PartiteHypergraph

private abbrev number (xs : List α) (p : α → Bool) := (xs.filter p).length

private theorem pack (xs : List α) (p q r : α → Bool)
    (pq : ∀ x, p x → q x → False) (pr : ∀ x, p x → r x → False)
    (qr : ∀ x, q x → r x → False) :
    number xs p + number xs q + number xs r ≤ xs.length := by
  induction xs with
  | nil => simp [number]
  | cons x xs ih =>
    have := pq x
    have := pr x
    have := qr x
    cases h : p x <;> cases k : q x <;> cases j : r x <;>
      simp_all [number] <;> omega

private theorem sum_cover (xs : List α) (p q r : α → Bool)
    (hit : ∀ x, p x → q x ∨ r x) :
    number xs p ≤ number xs q + number xs r := by
  induction xs with
  | nil => simp [number]
  | cons x xs ih =>
    have := hit x
    cases h : p x <;> cases k : q x <;> cases j : r x <;>
      simp_all [number] <;> omega

/-- If all disjoint neighborhoods contain more than two fifths of the rows,
the rows split into two intersecting families. -/
theorem two_classes_of_degree {H : PartiteHypergraph r m} (hm : H.MatchingAtMost 2) (d : Nat)
    (deg : ∀ e, d ≤ (H.disjointRows e).length) (size : 2*m < 5*d) :
    ∃ c : Fin m → Bool, ∀ x y, c x = c y → H.EdgesIntersect x y := by
  classical
  by_cases intersecting : H.IsIntersecting
  · exact ⟨fun _ => true,fun x y _ => intersecting x y⟩
  obtain ⟨a,b,dis⟩ : ∃ a b, ¬H.EdgesIntersect a b := by
    apply Classical.byContradiction
    intro h
    exact intersecting fun x y => Classical.byContradiction fun n => h ⟨x,y,n⟩
  let xs := List.finRange m
  let nb (a i : Fin m) := decide (¬H.EdgesIntersect i a)
  let touch (a x : Fin m) := ∃ i, nb a i ∧ nb x i
  have bound (a) : d ≤ number xs (nb a) := deg a
  have symm (x y) (mxy : H.EdgesIntersect x y) : H.EdgesIntersect y x := by
    obtain ⟨p,e⟩ := mxy
    exact ⟨p,e.symm⟩
  have apart {x y} (h : ¬H.EdgesIntersect x y) (i) (ix : nb x i) (iy : nb y i) : False :=
    h (meet_of_common_disjoint hm (of_decide_eq_true ix) (of_decide_eq_true iy))
  have covered (x) : touch a x ∨ touch b x := by
    apply Classical.byContradiction
    intro no
    have t := pack xs (nb a) (nb b) (nb x) (apart dis)
      (fun i ha hx => no (.inl ⟨i,ha,hx⟩)) (fun i hb hx => no (.inr ⟨i,hb,hx⟩))
    have := bound a
    have := bound b
    have := bound x
    have lx : xs.length = m := List.length_finRange
    rw [lx] at t
    omega
  let missing (a x i) := nb a i && !(nb x i)
  have few {a x} (h : touch a x) : number xs (missing a x) + 2*d ≤ m := by
    obtain ⟨z,za,zx⟩ := h
    have t := pack xs (missing a x) (nb x) (nb z)
      (fun i mem hx => by simp [missing,hx] at mem)
      (fun i mem hz => apart (fun h => of_decide_eq_true za (symm _ _ h)) i (Bool.and_eq_true_iff.mp mem).1 hz)
      (fun i => apart (fun h => of_decide_eq_true zx (symm _ _ h)) i)
    have := bound x
    have := bound z
    have lx : xs.length = m := List.length_finRange
    rw [lx] at t
    omega
  have same (a x y) (hx : touch a x) (hy : touch a y) : H.EdgesIntersect x y := by
    apply Classical.byContradiction
    intro dis
    have t := sum_cover xs (nb a) (missing a x) (missing a y) (fun i hi => by
      by_cases h : nb x i
      · have n : ¬ nb y i := apart dis i h
        exact .inr (by simp [missing,hi,n])
      · exact .inl (by simp [missing,hi,h]))
    have := few hx
    have := few hy
    have := bound a
    omega
  refine ⟨fun x => decide (touch a x),fun x y eq => ?_⟩
  by_cases hx : touch a x
  · exact same a x y hx (by simpa [hx] using eq.symm)
  · have hy : ¬touch a y := by simpa [hx] using eq.symm
    exact same b x y ((covered x).resolve_left hx) ((covered y).resolve_left hy)

/-- A rank-five family with the preceding disjoint-neighborhood bound has an eight-cover. -/
theorem cover_of_degree {H : PartiteHypergraph 5 m} (hm : H.MatchingAtMost 2) (d : Nat)
    (deg : ∀ e, d ≤ (H.disjointRows e).length) (size : 2*m < 5*d) : H.HasTransversalAtMost 8 := by
  classical
  obtain ⟨c,hi⟩ := two_classes_of_degree hm d deg size
  let rows (b : Bool) := (List.finRange m).filter fun a => c a == b
  have mem (a b) : a ∈ rows b ↔ c a = b := by simp [rows,List.mem_finRange]
  have classCover (b) := intersecting_five _ (H.subgraph (rows b))
    (fun i j => hi _ _ (((mem _ b).mp (List.getElem_mem ..)).trans ((mem _ b).mp (List.getElem_mem ..)).symm))
  obtain ⟨s,short,hs⟩ := classCover true
  obtain ⟨t,short',ht⟩ := classCover false
  refine ⟨s ++ t,by simp; omega,fun e => ?_⟩
  cases h : c e with
  | true =>
    obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp ((mem e true).mpr h)
    obtain ⟨v,hv,hit⟩ := hs ⟨j,hj⟩
    exact ⟨v,List.mem_append_left _ hv,by simpa [subgraph,eq] using hit⟩
  | false =>
    obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp ((mem e false).mpr h)
    obtain ⟨v,hv,hit⟩ := ht ⟨j,hj⟩
    exact ⟨v,List.mem_append_right _ hv,by simpa [subgraph,eq] using hit⟩

/-- Counterexamples to the eight-cover bound require at least 23 rows. -/
theorem minimum_rows {H : PartiteHypergraph 5 m} (hm : H.MatchingAtMost 2)
    (no : ¬H.HasTransversalAtMost 8) : 23 ≤ m := by
  apply Classical.byContradiction
  intro small
  exact no (cover_of_degree hm 9 (FiveMinimum.residual_size hm no) (by omega))

/-- Even a list containing just one representative per distinct row has at least 23 entries. -/
theorem minimum_representatives {H : PartiteHypergraph 5 m} (hm : H.MatchingAtMost 2)
    (no : ¬H.HasTransversalAtMost 8) (rows : List (Fin m))
    (rep : ∀ a, ∃ b ∈ rows, H.edge a = H.edge b) : 23 ≤ rows.length := by
  apply minimum_rows (H := H.subgraph rows)
  · intro ⟨f,hf⟩
    exact hm ⟨fun i => rows[(f i).val],hf⟩
  · rintro ⟨s,hs,hit⟩
    apply no
    refine ⟨s,hs,fun a => ?_⟩
    obtain ⟨b,hb,same⟩ := rep a
    obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp hb
    obtain ⟨z,hz,meets⟩ := hit ⟨j,hj⟩
    exact ⟨z,hz,by simpa [subgraph,eq,same] using meets⟩

end RyserNonIntersecting.FiveOrder
