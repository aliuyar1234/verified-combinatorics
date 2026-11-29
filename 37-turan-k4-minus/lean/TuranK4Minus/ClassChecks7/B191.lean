import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B191
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts6112 : run (FastHost.check) 6112 4 = true := by decide +kernel
private theorem hosts6116 : run (FastHost.check) 6116 4 = true := by decide +kernel
private theorem hosts6120 : run (FastHost.check) 6120 4 = true := by decide +kernel
private theorem hosts6124 : run (FastHost.check) 6124 4 = true := by decide +kernel
private theorem hosts6128 : run (FastHost.check) 6128 4 = true := by decide +kernel
private theorem hosts6132 : run (FastHost.check) 6132 4 = true := by decide +kernel
private theorem hosts6136 : run (FastHost.check) 6136 4 = true := by decide +kernel
private theorem hosts6140 : run (FastHost.check) 6140 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 6112 6144 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts6112) (sound hosts6116)) (join (sound hosts6120) (sound hosts6124))) (join (join (sound hosts6128) (sound hosts6132)) (join (sound hosts6136) (sound hosts6140)))) : Span (FastHost.check) 6112 6144) i lo hi
end TuranK4Minus.ClassChecks7.B191
