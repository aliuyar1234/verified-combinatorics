import Std

namespace TuzaSplit.Konig

private def Covers (E : List (α × β)) (P : List α) (D : List β) :=
  ∀ e ∈ E, e.1 ∈ P ∨ e.2 ∈ D

private theorem minimize (E : List (α × β)) (P : List α) (D : List β) (h : Covers E P D) :
    ∃ A B, Covers E A B ∧ ∀ X Y, Covers E X Y → A.length+B.length ≤ X.length+Y.length := by
  classical
  by_cases small : ∃ X Y, Covers E X Y ∧ X.length+Y.length < P.length+D.length
  · obtain ⟨X,Y,hc,lt⟩ := small
    exact minimize E X Y hc
  · exact ⟨P,D,h,fun X Y hc => Nat.le_of_not_gt (fun hn => small ⟨X,Y,hc,hn⟩)⟩
termination_by P.length+D.length

def Independent (a b : α × β) := a.1 ≠ b.1 ∧ a.2 ≠ b.2

/-- A bipartite edge list has a matching and a vertex cover of equal size
(up to the displayed inequality, which suffices by weak duality). -/
theorem packing_cover (E : List (α × β)) :
    ∃ (M : List (α × β)) (P : List α) (D : List β),
      M ⊆ E ∧ M.Pairwise Independent ∧
      (∀ e ∈ E, e.1 ∈ P ∨ e.2 ∈ D) ∧ P.length+D.length ≤ M.length := by
  classical
  obtain ⟨P,D,hc,opt⟩ := minimize E (E.map Prod.fst) [] (fun e he => .inl (List.mem_map.mpr ⟨e,he,rfl⟩))
  by_cases double : ∃ P' D', Covers E P' D' ∧ P'.length+D'.length ≤ P.length+D.length ∧
      ∃ e ∈ E, e.1 ∈ P' ∧ e.2 ∈ D'
  · obtain ⟨A,B,cover,cost,e,he,ha,hb⟩ := double
    let L := E.filter (fun e => decide (e.2 ∉ B))
    let R := E.filter (fun e => decide (e.1 ∉ A))
    have left (f) : f ∈ L ↔ f ∈ E ∧ f.2 ∉ B := by simp [L]
    have right (f) : f ∈ R ↔ f ∈ E ∧ f.1 ∉ A := by simp [R]
    have sl : L.length < E.length := List.length_filter_lt_length_iff_exists.mpr ⟨e,he,by simp [hb]⟩
    have sr : R.length < E.length := List.length_filter_lt_length_iff_exists.mpr ⟨e,he,by simp [ha]⟩
    obtain ⟨m,X,Y,sm,dm,cm,lm⟩ := packing_cover L
    obtain ⟨p,U,V,sp,dp,cp,lp⟩ := packing_cover R
    have boundA := opt X (Y ++ B) (by
      intro f hf
      by_cases z : f.2 ∈ B
      · exact .inr (List.mem_append_right _ z)
      · exact (cm f ((left f).mpr ⟨hf,z⟩)).imp_right (List.mem_append_left _))
    have boundB := opt (A ++ U) V (by
      intro f hf
      by_cases z : f.1 ∈ A
      · exact .inl (List.mem_append_left _ z)
      · exact (cp f ((right f).mpr ⟨hf,z⟩)).imp_left (List.mem_append_right _))
    refine ⟨m ++ p,A,B,?_,List.pairwise_append.mpr ⟨dm,dp,?_⟩,cover,?_⟩
    · intro f hf
      exact (List.mem_append.mp hf).elim (fun h => ((left f).mp (sm h)).1)
        (fun h => ((right f).mp (sp h)).1)
    · intro a ha b hb
      have ⟨ae,ab⟩ := (left a).mp (sm ha)
      have ⟨be,ba⟩ := (right b).mp (sp hb)
      have aa := (cover a ae).resolve_right ab
      have bb := (cover b be).resolve_left ba
      exact ⟨fun h => ba (h ▸ aa),fun h => ab (h ▸ bb)⟩
    · simp only [List.length_append] at *; omega
  · by_cases empty : E = []
    · subst E; exact ⟨[],[],[],by simp,by simp,by simp,by simp⟩
    obtain ⟨e,he⟩ := List.exists_mem_of_ne_nil _ empty
    let R := E.filter (fun f => decide (e.1 ≠ f.1 ∧ e.2 ≠ f.2))
    have right (f) : f ∈ R ↔ f ∈ E ∧ Independent e f := by simp [R,Independent]
    have sr : R.length < E.length := List.length_filter_lt_length_iff_exists.mpr ⟨e,he,by simp⟩
    obtain ⟨p,X,Y,sp,dp,cp,lp⟩ := packing_cover R
    have extension : Covers E (e.1::X) (e.2::Y) := by
      intro f hf
      by_cases x : e.1 = f.1
      · simp [x]
      by_cases y : e.2 = f.2
      · simp [y]
      have := cp f ((right f).mpr ⟨hf,x,y⟩)
      grind
    have less : P.length+D.length < (e.1::X).length+(e.2::Y).length :=
      Nat.lt_of_not_ge (fun ge => double ⟨_,_,extension,ge,e,he,List.mem_cons_self,List.mem_cons_self⟩)
    refine ⟨e::p,P,D,?_,List.pairwise_cons.mpr ⟨fun f hf => ((right f).mp (sp hf)).2,dp⟩,hc,?_⟩
    · intro f hf
      exact (List.mem_cons.mp hf).elim (fun eq => eq ▸ he) (fun h => ((right f).mp (sp h)).1)
    · simp only [List.length_cons] at *; omega
termination_by E.length
decreasing_by all_goals assumption

end TuzaSplit.Konig
