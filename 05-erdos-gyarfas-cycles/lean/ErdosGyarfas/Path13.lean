import ErdosGyarfas.Patterns.K13Part6
import ErdosGyarfas.Path12

namespace ErdosGyarfas.PathCertificates
open ForcingTree

theorem free13 {n} (pos : 0 < n) (G : FinGraph n) (md : G.MinDegAtLeast 3)
    (free : G.IsPkFree 13) : G.HasPow2Cycle :=
  rung pos G (l := 12) md free (free12 pos G md) ErdosGyarfas.Patterns.K13.f1768

end ErdosGyarfas.PathCertificates
