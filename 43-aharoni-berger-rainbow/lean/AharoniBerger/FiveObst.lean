import AharoniBerger.FiveObstPad
import AharoniBerger.FivePadCheck
import AharoniBerger.FiveTransport
import AharoniBerger.FiveTerminal

namespace AharoniBerger.FiveObst

open FourMixed (Matching)
open FiveObstBoards

/-- In any obstructing family of sizes 4,4,4,5, the first two short rows use
the same left vertices. The order of the three short rows is arbitrary. -/
theorem left_contains {L R : Nat} (f g h : Fin 4 → Fin L × Fin R) (q : Fin 5 → Fin L × Fin R)
    (hf : Matching f) (hg : Matching g) (hh : Matching h) (hq : Matching q)
    (fail : ¬ FiveParallel.FourRainbow f g h q) : ∀ i, ∃ j, (f i).1 = (g j).1 := by
  intro i
  apply Classical.byContradiction
  intro miss
  have leftInj {k : Nat} (a : Fin k → Fin L × Fin R) (ha : Matching a) :
      Function.Injective (fun j => (a j).1) := fun {u v} eq =>
    Classical.byContradiction fun ne => (ha u v ne).1 eq
  obtain ⟨s,hs,x,z,lab,hn,mx0,mx1,mz0,mz2,p0,p1,p2,p3⟩ :=
    padding _ _ _ _ (leftInj f hf) (leftInj g hg) (leftInj h hh) (leftInj q hq)
      i (fun j eq => miss ⟨j,eq⟩)
  obtain ⟨t,ht,perm,lab₂,hperm,h3,row⟩ := pad_maps s hs x z hn mx0 mx1 mz0 mz2
  apply fail
  apply transport t (FiveTerminal.good t ht) perm hperm h3 (lab₂ ∘ lab) f g h q hf hg hh hq
  · simpa only [List.map_map, Function.comp_def] using (p0.map lab₂).trans (row 0)
  · simpa only [List.map_map, Function.comp_def] using (p1.map lab₂).trans (row 1)
  · simpa only [List.map_map, Function.comp_def] using (p2.map lab₂).trans (row 2)
  · simpa only [List.map_map, Function.comp_def] using (p3.map lab₂).trans (row 3)

end AharoniBerger.FiveObst
