import ErdosGyarfas.Rows.K15Proof110
import ErdosGyarfas.Path14

namespace ErdosGyarfas.PathCertificates

theorem free15 {n} (pos : 0 < n) (G : FinGraph n) (md : G.MinDegAtLeast 3)
    (free : G.IsPkFree 15) : G.HasPow2Cycle :=
  ForcingTree.rung pos G (l := 14) md free (free14 pos G md)
    (RowForcing.pathRoot ErdosGyarfas.Rows.K15.f23858 (by decide +kernel))

end ErdosGyarfas.PathCertificates
