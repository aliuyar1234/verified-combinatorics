import VertexFolkman.Proof14
import VertexFolkman.Proof61
import VertexFolkman.Proof51
import VertexFolkman.Proof23
import VertexFolkman.Targets

namespace VertexFolkman.Solution

/-- Trivial sanity check: the empty graph on 1 vertex is `K₄`-free. -/
theorem empty1_k4free : (⟨fun _ _ => false, fun _ => rfl, fun _ _ => rfl⟩ : FinGraph 1).IsK4Free := by
  intro a b c d h
  exact Bool.noConfusion h.1

theorem fv334Upper14 : Fv334Upper 14 :=
  ⟨Witness14.graph, Witness14.free, Witness14.arrows⟩

theorem calibration : Target_Fv334_Le14 := fv334Upper14

/-- House of Graphs 54024, from the 2026 construction. -/
theorem fv3334Upper51 : Fv3334Upper 51 :=
  ⟨Witness51.graph, Witness51.free, Witness51.arrows⟩

/-- An independently enumerated circulant, with adjacency given by Witness61.byDistance. -/
theorem fv3334Upper61 : Fv3334Upper 61 :=
  ⟨Witness61.graph, Witness61.free, Witness61.arrows⟩

theorem beat66 : Target_Fv3334_Beat66 := ⟨51, by decide, fv3334Upper51⟩

theorem le60 : Target_Fv3334_Le60 := ⟨51, by decide, fv3334Upper51⟩

theorem le55 : Target_Fv3334_Le55 := ⟨51, by decide, fv3334Upper51⟩

/-- Reproduces the published 23-vertex upper bound. -/
theorem fv445Upper23 : Fv445Upper 23 :=
  ⟨Witness23.graph, Witness23.free, Witness23.arrows⟩

end VertexFolkman.Solution
