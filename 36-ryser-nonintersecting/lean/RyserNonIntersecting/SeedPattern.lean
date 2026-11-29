import RyserNonIntersecting.Replay
import RyserNonIntersecting.Projection

namespace RyserNonIntersecting.Replay

/-- Each column of a seed can be relabelled independently. The row and column
orders supplied by an orbit certificate need only preserve the column equality
relations. The same relabelling extends injectively to the whole hypergraph. -/
theorem model_of_seed_pattern (M : Model r k A)
    (part : Fin r → Fin r) (perm : ((List.finRange r).map part).Perm (List.finRange r))
    (edge : Fin n → Fin M.m) (seed : Fin n → Fin r → Nat)
    (pattern : ∀ i a b, M.H.edge (edge a) (part i) = M.H.edge (edge b) (part i) ↔
      seed a i = seed b i) :
    Nonempty (Model r k ((List.finRange n).map fun a => (List.finRange r).map (seed a))) := by
  classical
  let old (i : Fin r) (a : Fin n) := M.H.edge (edge a) (part i)
  let limit (i : Fin r) := ((List.finRange n).map fun a => seed a i).sum + 1
  have small (i a) : seed a i < limit i := by
    have h : seed a i ∈ (List.finRange n).map (fun j => seed j i) :=
      List.mem_map_of_mem (a := a) (List.mem_finRange a)
    have bound (ls : List Nat) (v : Nat) (hv : v ∈ ls) : v ≤ ls.sum := by
      induction ls with
      | nil => simp at hv
      | cons b bs ih =>
        rcases List.mem_cons.mp hv with rfl | rest
        · simp
        · simp only [List.sum_cons]
          exact Nat.le_trans (ih rest) (Nat.le_add_left ..)
    have := bound _ _ h
    dsimp [limit]
    omega
  let enc (i : Fin r) (v : Nat) := if h : ∃ a, old i a = v then seed h.choose i else limit i + v
  let dec (i : Fin r) (v : Nat) := if h : ∃ a, seed a i = v then old i h.choose else v - limit i
  have seen (i a) : enc i (old i a) = seed a i := by
    have h : ∃ b, old i b = old i a := ⟨a,rfl⟩
    exact (dite_eq_left h).trans ((pattern i _ _).1 h.choose_spec)
  have inv (i v) : dec i (enc i v) = v := by
    by_cases h : ∃ a, old i a = v
    · obtain ⟨a,rfl⟩ := h
      rw [seen]
      have m : ∃ b, seed b i = seed a i := ⟨a,rfl⟩
      exact (dite_eq_left m).trans ((pattern i _ _).2 m.choose_spec)
    · have m : ¬ ∃ a, seed a i = limit i + v := by
        rintro ⟨a,eq⟩
        have := small i a
        omega
      simp [enc,dec,h,m]
  have inj (i : Fin r) (u v : Nat) : enc i u = enc i v ↔ u = v :=
    ⟨fun e => (inv i u).symm.trans ((congrArg (dec i) e).trans (inv i v)),congrArg _⟩
  let G : PartiteHypergraph r M.m := ⟨fun e i => enc i (M.H.edge e (part i))⟩
  have lim (a b) : overlap (values G a) (values G b) = overlap (values M.H a) (values M.H b) := by
    let test (i : Fin r) := M.H.edge a i == M.H.edge b i
    have eq : ((List.finRange r).map fun i => G.edge a i == G.edge b i) =
        (((List.finRange r).map part).map test) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro i _
      apply Bool.eq_iff_iff.mpr
      simpa [G,test] using inj i (M.H.edge a (part i)) (M.H.edge b (part i))
    simpa only [values,overlap,List.zipWith_map,List.zipWith_self,eq,test] using
      (show (((List.finRange r).map fun i => G.edge a i == G.edge b i).count true) =
        ((List.finRange r).map test).count true from eq ▸ (perm.map test).count_eq true)
  refine ⟨{m := M.m, H := G, intersect := ?_, noCover := ?_, limited := ?_, present := ?_}⟩
  · intro a b
    obtain ⟨j,h⟩ := M.intersect a b
    obtain ⟨i,_,hi⟩ := List.mem_map.mp (perm.mem_iff.mpr (List.mem_finRange j))
    exact ⟨i,(inj i _ _).2 (hi ▸ h)⟩
  · rintro ⟨S,hs,hit⟩
    apply M.noCover
    let back (p : Fin r × Nat) := (part p.1,dec p.1 p.2)
    refine ⟨S.map back,by simpa using hs,?_⟩
    intro a
    obtain ⟨p,hp,he⟩ := hit a
    exact ⟨back p,List.mem_map_of_mem hp,(inv _ _).symm.trans (congrArg (dec p.1) he)⟩
  · intro a b
    dsimp only
    rw [lim]
    obtain ⟨h,hk | he⟩ := M.limited a b
    · exact ⟨h,Or.inl hk⟩
    · refine ⟨h,Or.inr (List.map_congr_left fun i _ => (inj i _ _).2 ?_)⟩
      have := congrArg (fun x => atPart x (part i)) he
      simpa [values,atPart,(part i).isLt] using this
  · intro row hr
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hr
    exact ⟨edge a,List.map_congr_left fun i _ => seen i a⟩

end RyserNonIntersecting.Replay
