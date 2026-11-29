import ErdosGyarfas.Patterns.K11Part1
import ErdosGyarfas.Path10

namespace ErdosGyarfas.PathCertificates
open ForcingTree

theorem free11 {n} (pos : 0 < n) (G : FinGraph n) (md : G.MinDegAtLeast 3)
    (free : G.IsPkFree 11) : G.HasPow2Cycle :=
  rung pos G (l := 10) md free (free10 pos G md) ErdosGyarfas.Patterns.K11.f228

end ErdosGyarfas.PathCertificates
