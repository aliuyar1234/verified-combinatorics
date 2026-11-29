import ErdosGyarfas.Rows.K16Proof126
import ErdosGyarfas.Path15

namespace ErdosGyarfas.PathCertificates

theorem free16 {n} (pos : 0 < n) (G : FinGraph n) (md : G.MinDegAtLeast 3)
    (free : G.IsPkFree 16) : G.HasPow2Cycle :=
  ForcingTree.rung pos G (l := 15) md free (free15 pos G md)
    (PackedForcing.pathRoot ErdosGyarfas.Rows.K16.f44208 (by decide +kernel))

end ErdosGyarfas.PathCertificates
