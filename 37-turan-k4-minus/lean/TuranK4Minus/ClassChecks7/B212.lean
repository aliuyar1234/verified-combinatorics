import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B212
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts6784 : run (FastHost.check) 6784 4 = true := by decide +kernel
private theorem hosts6788 : run (FastHost.check) 6788 4 = true := by decide +kernel
private theorem hosts6792 : run (FastHost.check) 6792 4 = true := by decide +kernel
private theorem hosts6796 : run (FastHost.check) 6796 4 = true := by decide +kernel
private theorem hosts6800 : run (FastHost.check) 6800 4 = true := by decide +kernel
private theorem hosts6804 : run (FastHost.check) 6804 4 = true := by decide +kernel
private theorem hosts6808 : run (FastHost.check) 6808 4 = true := by decide +kernel
private theorem hosts6812 : run (FastHost.check) 6812 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 6784 6816 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts6784) (sound hosts6788)) (join (sound hosts6792) (sound hosts6796))) (join (join (sound hosts6800) (sound hosts6804)) (join (sound hosts6808) (sound hosts6812)))) : Span (FastHost.check) 6784 6816) i lo hi
end TuranK4Minus.ClassChecks7.B212
