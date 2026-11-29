import RyserConjecture.Forcing
import RyserConjecture.Targets

namespace RyserConjecture

/-- Size bound for the standard branching search for a t-vertex cover. -/
def witnessBound (r : Nat) : Nat → Nat
  | 0 => 1
  | d+1 => 1 + r*witnessBound r d

private def avoids {H : PartiteHypergraph r m} (a : Fin m) (S : List (Fin r × Nat)) :=
  ∀ p ∈ S, H.edge a p.1 ≠ p.2

private theorem finiteWitness {H : PartiteHypergraph r m} (no : ¬H.HasTransversalAtMost t)
    (d : Nat) (P : List (Fin r × Nat)) (budget : P.length+d ≤ t) :
    ∃ rows : List (Fin m), rows.length ≤ witnessBound r d ∧
      ∀ Q : List (Fin r × Nat), Q.length ≤ d → ∃ a ∈ rows, avoids (H := H) a P ∧ avoids (H := H) a Q := by
  classical
  induction d generalizing P with
  | zero =>
    obtain ⟨a,ha⟩ := PartiteHypergraph.avoidingEdge no P (by omega)
    refine ⟨[a],by simp [witnessBound],?_⟩
    intro Q h
    cases Q with
    | nil => exact ⟨a,by simp,ha,by simp [avoids]⟩
    | cons => simp at h
  | succ d ih =>
    obtain ⟨a,ha⟩ := PartiteHypergraph.avoidingEdge no P (by omega)
    let v (i : Fin r) := (i,H.edge a i)
    have child (i) := ih (v i :: P) (by simp; omega)
    let L (i : Fin r) := Classical.choose (child i)
    have specs (i : Fin r) := Classical.choose_spec (child i)
    have size (I : List (Fin r)) : (I.flatMap L).length ≤ I.length*witnessBound r d := by
      induction I with
      | nil => simp
      | cons j js ih' =>
        have hj : (L j).length ≤ witnessBound r d := (specs j).1
        simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
        omega
    refine ⟨a :: (List.finRange r).flatMap L,?_,?_⟩
    · have h := size (List.finRange r)
      simp only [List.length_finRange] at h
      simp only [List.length_cons,witnessBound]
      omega
    intro Q hq
    by_cases hit : ∃ p ∈ Q, H.edge a p.1 = p.2
    · obtain ⟨⟨i,y⟩,hp,he⟩ := hit
      change H.edge a i = y at he
      subst y
      have hv : v i ∈ Q := hp
      have short := List.length_erase_of_mem hv
      obtain ⟨w,hw,hp',hq'⟩ := (specs i).2 (Q.erase (v i)) (by omega)
      refine ⟨w,List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨i,List.mem_finRange i,hw⟩),
        fun p hp => hp' _ (List.mem_cons_of_mem _ hp),?_⟩
      intro p hpm
      by_cases e : p = v i
      · exact e ▸ hp' (v i) List.mem_cons_self
      · exact hq' _ ((List.mem_erase_of_ne e).2 hpm)
    · exact ⟨a,List.mem_cons_self,ha,fun p hp h => hit ⟨p,hp,h⟩⟩

private def restrictRows (H : PartiteHypergraph r m) (L : List (Fin m)) :
    PartiteHypergraph r L.length := ⟨fun a => H.edge L[a.val]⟩

private theorem smallerBad {H : PartiteHypergraph r m} (no : ¬H.HasTransversalAtMost t) :
    ∃ L : List (Fin m), L.length ≤ witnessBound r t ∧ ¬(restrictRows H L).HasTransversalAtMost t := by
  obtain ⟨L,hlen,bad⟩ := finiteWitness no t [] (by simp)
  refine ⟨L,hlen,?_⟩
  rintro ⟨S,hs,hit⟩
  obtain ⟨a,ha,_,avoidsS⟩ := bad S hs
  obtain ⟨j,hj,e⟩ := List.mem_iff_getElem.mp ha
  obtain ⟨p,hp,h⟩ := hit ⟨j,hj⟩
  exact avoidsS p hp (by simpa [restrictRows,e] using h)

/-- It suffices to check finitely many edge counts even without a linearity
hypothesis. Labels can still be arbitrary natural numbers. -/
theorem bounded_intersecting_iff (r : Nat) : Target_Ryser_Intersecting r ↔
    ∀ m ≤ witnessBound r (r-1), ∀ H : PartiteHypergraph r m,
      H.IsIntersecting → H.HasTransversalAtMost (r-1) := by
  refine ⟨fun h m _ => h m,?_⟩
  intro bounded m H hi
  apply Classical.byContradiction
  intro no
  obtain ⟨L,hl,bad⟩ := smallerBad no
  exact bad (bounded _ hl _ (fun a b => hi L[a.val] L[b.val]))

theorem bounded_matching_iff (r ν : Nat) : Target_Ryser r ν ↔
    ∀ m ≤ witnessBound r ((r-1)*ν), ∀ H : PartiteHypergraph r m,
      H.MatchingAtMost ν → H.HasTransversalAtMost ((r-1)*ν) := by
  refine ⟨fun h m _ => h m,?_⟩
  intro bounded m H hm
  apply Classical.byContradiction
  intro no
  obtain ⟨L,hl,bad⟩ := smallerBad no
  apply bad (bounded _ hl _ ?_)
  intro ⟨f,hf⟩
  exact hm ⟨fun i => L[(f i).val],hf⟩

theorem bounded_six_iff : Target_Ryser_r6_nu1 ↔
    ∀ m ≤ 9331, ∀ H : PartiteHypergraph 6 m, H.IsIntersecting → H.HasTransversalAtMost 5 :=
  bounded_intersecting_iff 6

end RyserConjecture
