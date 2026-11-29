import ErdosGyarfas.Rows.K17Proof279
import ErdosGyarfas.Path16

namespace ErdosGyarfas.PathCertificates

theorem free17 {n} (pos : 0 < n) (G : FinGraph n) (md : G.MinDegAtLeast 3)
    (free : G.IsPkFree 17) : G.HasPow2Cycle :=
  ForcingTree.rung pos G (l := 16) md free (free16 pos G md)
    (PackedForcing.pathRoot ErdosGyarfas.Rows.K17.f93207 (by decide +kernel))

end ErdosGyarfas.PathCertificates
