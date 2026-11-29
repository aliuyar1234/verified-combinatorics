import ErdosGyarfas.Rows.K14Proof24
import ErdosGyarfas.Path13

namespace ErdosGyarfas.PathCertificates

theorem free14 {n} (pos : 0 < n) (G : FinGraph n) (md : G.MinDegAtLeast 3)
    (free : G.IsPkFree 14) : G.HasPow2Cycle :=
  ForcingTree.rung pos G (l := 13) md free (free13 pos G md)
    (RowForcing.pathRoot ErdosGyarfas.Rows.K14.f6232 (by decide +kernel))

end ErdosGyarfas.PathCertificates
