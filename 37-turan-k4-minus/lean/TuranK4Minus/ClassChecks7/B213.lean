import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B213
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts6816 : run (FastHost.check) 6816 4 = true := by decide +kernel
private theorem hosts6820 : run (FastHost.check) 6820 4 = true := by decide +kernel
private theorem hosts6824 : run (FastHost.check) 6824 4 = true := by decide +kernel
private theorem hosts6828 : run (FastHost.check) 6828 4 = true := by decide +kernel
private theorem hosts6832 : run (FastHost.check) 6832 4 = true := by decide +kernel
private theorem hosts6836 : run (FastHost.check) 6836 4 = true := by decide +kernel
private theorem hosts6840 : run (FastHost.check) 6840 4 = true := by decide +kernel
private theorem hosts6844 : run (FastHost.check) 6844 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 6816 6848 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts6816) (sound hosts6820)) (join (sound hosts6824) (sound hosts6828))) (join (join (sound hosts6832) (sound hosts6836)) (join (sound hosts6840) (sound hosts6844)))) : Span (FastHost.check) 6816 6848) i lo hi
end TuranK4Minus.ClassChecks7.B213
