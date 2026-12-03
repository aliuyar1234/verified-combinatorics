import ReedTriangleFree.Core
import ReedTriangleFree.Subgraph
import ReedTriangleFree.Independent
import ReedTriangleFree.Kempe
import ReedTriangleFree.MaxCut
import ReedTriangleFree.Regular

namespace ReedTriangleFree

/-- Baseline sanity theorem: empty graph on 0 vertices is `k`-colorable for any `k`. -/
theorem empty_colorable (k : Nat) (G : FinGraph 0) : G.Colorable k :=
  ⟨fun u => Fin.elim0 u, fun u => Fin.elim0 u⟩

end ReedTriangleFree
