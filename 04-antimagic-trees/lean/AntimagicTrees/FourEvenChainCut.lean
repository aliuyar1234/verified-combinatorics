import AntimagicTrees.FourEven

namespace AntimagicTrees

theorem four_even_chain_cut {q} (T : FinTree (q+1)) (odd : q%2=1) (r a b c z : Fin (q+1))
    (nd : [r,a,b,c].Nodup) (names : ∀ v, T.deg v=2 ↔ v=r ∨ v=a ∨ v=b ∨ v=c)
    (high : 3≤T.deg z) (edge : T.adj c z=true) (pc : parent T r c≠z)
    (independent : T.adj a b=false) (protect : q=11 → T.adj r b=false) : IsAntimagic T := by
  have dr := (names r).2 (by simp)
  have da := (names a).2 (by simp)
  have db := (names b).2 (by simp)
  have dc := (names c).2 (by simp)
  have nr : z≠r := by intro e; subst z; omega
  have za : z≠a := by intro e; subst z; omega
  have zb : z≠b := by intro e; subst z; omega
  have arity v : (children T r v).length=1 ↔ v=a ∨ v=b ∨ v=c := by
    have h := degree_children T r v
    have split := names v
    have hn := nd
    simp at hn
    by_cases eq : v=r
    · subst v; simp at h; grind
    · simp [eq] at h; omega
  obtain ⟨x,hx⟩ := singleton_of_length (children T r c) ((arity c).2 (by simp))
  have atZ := ((adjacent_orientation T r c z edge).resolve_left (fun h => pc h.1)).1
  have mem := (member_child T r c z).2 ⟨nr,atZ⟩
  have eq : z=x := by simpa [hx] using mem
  subst x
  apply even_cut_and_swap T odd r a b c z nd arity hx za zb independent (by omega)
  intro eleven same _
  right
  have hr := degree_children T r r
  simp at hr
  refine ⟨by omega,?_⟩
  intro atRoot
  have br : b≠r := by simp at nd; grind
  have adjacent := (parent_spec T r b br).1
  rw [←same,atRoot,protect eleven] at adjacent
  contradiction

end AntimagicTrees
