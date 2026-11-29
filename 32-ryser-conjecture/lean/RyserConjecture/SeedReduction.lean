import RyserConjecture.SeedOrbit
import RyserConjecture.SixReduction

namespace RyserConjecture

open Replay

/-- A finite, labelled projected matching. Entries are row indices of first
occurrences on the matching, so all values lie between zero and five. -/
abbrev SixSeed := Fin 6 → Fin 6 → Fin 6

def SixSeed.board (s : SixSeed) : Board :=
  (List.finRange 6).map fun a => (List.finRange 6).map fun i => (s a i).val

def SixSeed.admissible (s : SixSeed) : Prop :=
  (∀ a, s a 4 = a ∧ s a 5 = a) ∧ (∀ a b, ∃ i, s a i = s b i)

theorem sixSeed_of_model (M : Model 6 k []) :
    ∃ s : SixSeed, s.admissible ∧ Nonempty (Model 6 k s.board) := by
  obtain ⟨f,hm⟩ := PartiteHypergraph.projectedMatching_of_noCover M.noCover 4 5
  let col (i : Fin 6) := (List.finRange 6).map fun j => M.H.edge (f j) i
  have mem (a i : Fin 6) : M.H.edge (f a) i ∈ col i :=
    List.mem_map_of_mem (a := a) (List.mem_finRange a)
  let s : SixSeed := fun a i =>
    ⟨(col i).idxOf (M.H.edge (f a) i),by simpa [col] using List.idxOf_lt_length_of_mem (mem a i)⟩
  have get (a i) : M.H.edge (f (s a i)) i = M.H.edge (f a) i := by
    have h := List.getElem_idxOf (xs := col i) (List.idxOf_lt_length_of_mem (mem a i))
    simpa only [col,List.getElem_map,List.getElem_finRange,Fin.cast_mk] using h
  have equal (i a b) : M.H.edge (f a) i = M.H.edge (f b) i ↔ (s a i).val = (s b i).val := by
    constructor
    · intro e
      exact congrArg (col i |>.idxOf) e
    · intro e
      exact (get a i).symm.trans ((congrArg (fun j => M.H.edge (f j) i) (Fin.ext e)).trans (get b i))
  refine ⟨s,⟨fun a => ⟨hm.1 _ _ (get a 4),hm.2 _ _ (get a 5)⟩,?_⟩,?_⟩
  · intro a b
    obtain ⟨i,h⟩ := M.intersect (f a) (f b)
    exact ⟨i,Fin.ext ((equal i a b).1 h)⟩
  · exact model_of_seed_pattern M id (by simp) f (fun a i => (s a i).val) equal

/-- The finite seed classification and the corresponding forcing trees suffice
for the unrestricted target, with no bound on the size of an extension. -/
theorem ryser_r6_of_six_seeds
    (closed : ∀ s : SixSeed, s.admissible → Model 6 4 s.board → False) :
    Target_Ryser_r6_nu1 := by
  intro m H hi
  apply Classical.byContradiction
  intro hn
  obtain ⟨s,hs,⟨M⟩⟩ := sixSeed_of_model (k := 4) ⟨m,H,hi,hn,sixConditions H hi hn,by simp⟩
  exact closed s hs M

end RyserConjecture
