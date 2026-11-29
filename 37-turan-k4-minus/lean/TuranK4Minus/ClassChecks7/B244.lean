import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B244
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts7808 : run (FastHost.check) 7808 4 = true := by decide +kernel
private theorem hosts7812 : run (FastHost.check) 7812 4 = true := by decide +kernel
private theorem hosts7816 : run (FastHost.check) 7816 4 = true := by decide +kernel
private theorem hosts7820 : run (FastHost.check) 7820 4 = true := by decide +kernel
private theorem hosts7824 : run (FastHost.check) 7824 4 = true := by decide +kernel
private theorem hosts7828 : run (FastHost.check) 7828 4 = true := by decide +kernel
private theorem hosts7832 : run (FastHost.check) 7832 4 = true := by decide +kernel
private theorem hosts7836 : run (FastHost.check) 7836 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 7808 7840 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts7808) (sound hosts7812)) (join (sound hosts7816) (sound hosts7820))) (join (join (sound hosts7824) (sound hosts7828)) (join (sound hosts7832) (sound hosts7836)))) : Span (FastHost.check) 7808 7840) i lo hi
end TuranK4Minus.ClassChecks7.B244
