import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B150
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts4800 : run (FastHost.check) 4800 4 = true := by decide +kernel
private theorem hosts4804 : run (FastHost.check) 4804 4 = true := by decide +kernel
private theorem hosts4808 : run (FastHost.check) 4808 4 = true := by decide +kernel
private theorem hosts4812 : run (FastHost.check) 4812 4 = true := by decide +kernel
private theorem hosts4816 : run (FastHost.check) 4816 4 = true := by decide +kernel
private theorem hosts4820 : run (FastHost.check) 4820 4 = true := by decide +kernel
private theorem hosts4824 : run (FastHost.check) 4824 4 = true := by decide +kernel
private theorem hosts4828 : run (FastHost.check) 4828 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 4800 4832 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts4800) (sound hosts4804)) (join (sound hosts4808) (sound hosts4812))) (join (join (sound hosts4816) (sound hosts4820)) (join (sound hosts4824) (sound hosts4828)))) : Span (FastHost.check) 4800 4832) i lo hi
end TuranK4Minus.ClassChecks7.B150
