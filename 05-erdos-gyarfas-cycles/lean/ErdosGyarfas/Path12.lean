import ErdosGyarfas.Patterns.K12Part3
import ErdosGyarfas.Path11

namespace ErdosGyarfas.PathCertificates
open ForcingTree

theorem free12 {n} (pos : 0 < n) (G : FinGraph n) (md : G.MinDegAtLeast 3)
    (free : G.IsPkFree 12) : G.HasPow2Cycle :=
  rung pos G (l := 11) md free (free11 pos G md) ErdosGyarfas.Patterns.K12.f699

end ErdosGyarfas.PathCertificates
