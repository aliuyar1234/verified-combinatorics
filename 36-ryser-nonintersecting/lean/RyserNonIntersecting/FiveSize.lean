import RyserNonIntersecting.FiveOrder
import RyserNonIntersecting.FiveIncidence

namespace RyserNonIntersecting
open PartiteHypergraph

namespace FiveSize

private def bound : Nat → Nat
  | 0 => 1
  | n+1 => (2*(n+1)) * bound n

private def fits (H : PartiteHypergraph 5 m) (Q : List (Fin 5 × Nat)) (a : Fin m) :=
  ∀ v ∈ Q, H.edge a v.1 = v.2

/-- A failed eight-cover in rank five has at most 3,840 distinct edges,
even when the input repeats rows. The list represents the whole family. -/
theorem distinct_rows {H : PartiteHypergraph 5 m} (hm : H.MatchingAtMost 2)
    (no : ¬H.HasTransversalAtMost 8) :
    ∃ rows : List (Fin m), rows.length ≤ 3840 ∧ ∀ a, ∃ b ∈ rows, H.edge a = H.edge b := by
  classical
  obtain ⟨f,hf⟩ := projectedMatching_of_noCover no 0 1
  have countRows (n : Nat) (Q : List (Fin 5 × Nat)) (free : List (Fin 5))
      (len : free.length = n) (size : Q.length + n = 5)
      (parts : ∀ p, p ∈ free ∨ ∃ v, (p,v) ∈ Q) :
      ∃ rows : List (Fin m), rows.length ≤ bound n ∧
        ∀ a, fits H Q a → ∃ b ∈ rows, H.edge a = H.edge b := by
    induction n generalizing Q free with
    | zero =>
      by_cases ex : ∃ a, fits H Q a
      · obtain ⟨b,hb⟩ := ex
        refine ⟨[b],by simp [bound],fun a ha => ⟨b,by simp,funext fun p => ?_⟩⟩
        have nil := List.length_eq_zero_iff.mp len
        obtain ⟨v,hv⟩ := (parts p).resolve_left (by simp [nil])
        exact (ha _ hv).trans (hb _ hv).symm
      · exact ⟨[],by simp [bound],fun a ha => False.elim (ex ⟨a,ha⟩)⟩
    | succ n ih =>
      obtain ⟨u,v,dis,avoid,_⟩ := five_incidence hm no f hf Q (by omega)
      let choices := free.flatMap fun p => [(p,H.edge u p),(p,H.edge v p)]
      have length (xs : List (Fin 5)) :
          (xs.flatMap fun p => [(p,H.edge u p),(p,H.edge v p)]).length = 2*xs.length := by
        induction xs with
        | nil => rfl
        | cons _ xs h => simp [Nat.mul_succ,h]
      have available (w) (hw : w ∈ choices) : w.1 ∈ free := by
        obtain ⟨p,hp,h⟩ := List.mem_flatMap.mp hw
        simp only [List.mem_cons,List.not_mem_nil,or_false] at h
        rcases h with rfl|rfl <;> exact hp
      have next (w) (hw : w ∈ choices) :=
        ih (w :: Q) (free.erase w.1)
          (by rw [List.length_erase_of_mem (available w hw),len]; omega)
          (by simp; omega)
          (fun p => by
            by_cases same : p = w.1
            · right; exact ⟨w.2,by simp [same]⟩
            rcases parts p with h|⟨val,h⟩
            · exact .inl ((List.mem_erase_of_ne same).mpr h)
            · exact .inr ⟨val,List.mem_cons_of_mem _ h⟩)
      let sub (w : Fin 5 × Nat) := if h : w ∈ choices then (next w h).choose else []
      have spec (w) (hw : w ∈ choices) := (next w hw).choose_spec
      have total (l : List (Fin 5 × Nat)) : (l.flatMap sub).length ≤ l.length * bound n := by
        induction l with
        | nil => simp
        | cons w l h =>
          have short : (sub w).length ≤ bound n := by
            by_cases hw : w ∈ choices
            · simpa [sub,hw] using (spec w hw).1
            · simp [sub,hw]
          simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
          omega
      refine ⟨choices.flatMap sub,by simpa only [bound,choices,length,len] using total choices,?_⟩
      intro a ha
      have meets : H.EdgesIntersect a u ∨ H.EdgesIntersect a v :=
        Classical.byContradiction fun h => dis (meet_of_common_disjoint hm (fun m => h (.inl m)) (fun m => h (.inr m)))
      have pick : ∃ w ∈ choices, H.edge a w.1 = w.2 := by
        rcases meets with ⟨p,h⟩|⟨p,h⟩
        · have fp := (parts p).resolve_right (fun ⟨t,ht⟩ => (avoid _ ht).1 (h ▸ ha (p,t) ht))
          exact ⟨_,List.mem_flatMap.mpr ⟨p,fp,List.mem_cons_self⟩,h⟩
        · have fp := (parts p).resolve_right (fun ⟨t,ht⟩ => (avoid _ ht).2 (h ▸ ha (p,t) ht))
          exact ⟨(p,H.edge v p),List.mem_flatMap.mpr ⟨p,fp,by simp⟩,h⟩
      obtain ⟨w,hw,hit⟩ := pick
      have fits' : fits H (w::Q) a := by intro z hz; rcases List.mem_cons.mp hz with rfl|h; exact hit; exact ha _ h
      obtain ⟨b,hb,eq⟩ := (spec w hw).2 a fits'
      exact ⟨b,List.mem_flatMap.mpr ⟨w,hw,by simpa [sub,hw] using hb⟩,eq⟩
  obtain ⟨rows,short,full⟩ := countRows 5 [] (List.finRange 5) (by decide) (by decide) (fun p => .inl (List.mem_finRange p))
  exact ⟨rows,short,fun a => full a (by simp [fits])⟩

theorem bounded_iff : Target_Ryser_r5_nu2 ↔
    ∀ m, 23 ≤ m → m ≤ 3840 → ∀ H : PartiteHypergraph 5 m, H.MatchingAtMost 2 → H.HasTransversalAtMost 8 := by
  refine ⟨fun h m _ _ => h m,?_⟩
  intro bounded m H hm
  apply Classical.byContradiction
  intro no
  obtain ⟨rows,short,full⟩ := distinct_rows hm no
  have smallMatching : (H.subgraph rows).MatchingAtMost 2 := by
    intro ⟨f,h⟩
    exact hm ⟨fun i => rows[(f i).val],h⟩
  obtain ⟨S,hs,hit⟩ := bounded _ (FiveOrder.minimum_representatives hm no rows full) short _ smallMatching
  apply no
  refine ⟨S,hs,fun a => ?_⟩
  obtain ⟨b,hb,eq⟩ := full a
  obtain ⟨j,hj,idx⟩ := List.mem_iff_getElem.mp hb
  simpa [subgraph,idx,eq] using hit ⟨j,hj⟩

end FiveSize
end RyserNonIntersecting
