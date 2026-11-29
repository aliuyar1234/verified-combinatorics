import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B175
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts5600 : run (FastHost.check) 5600 4 = true := by decide +kernel
private theorem hosts5604 : run (FastHost.check) 5604 4 = true := by decide +kernel
private theorem hosts5608 : run (FastHost.check) 5608 4 = true := by decide +kernel
private theorem hosts5612 : run (FastHost.check) 5612 4 = true := by decide +kernel
private theorem hosts5616 : run (FastHost.check) 5616 4 = true := by decide +kernel
private theorem hosts5620 : run (FastHost.check) 5620 4 = true := by decide +kernel
private theorem hosts5624 : run (FastHost.check) 5624 4 = true := by decide +kernel
private theorem hosts5628 : run (FastHost.check) 5628 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 5600 5632 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts5600) (sound hosts5604)) (join (sound hosts5608) (sound hosts5612))) (join (join (sound hosts5616) (sound hosts5620)) (join (sound hosts5624) (sound hosts5628)))) : Span (FastHost.check) 5600 5632) i lo hi
end TuranK4Minus.ClassChecks7.B175
