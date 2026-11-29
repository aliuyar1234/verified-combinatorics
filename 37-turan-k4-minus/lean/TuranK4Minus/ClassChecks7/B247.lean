import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B247
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts7904 : run (FastHost.check) 7904 4 = true := by decide +kernel
private theorem hosts7908 : run (FastHost.check) 7908 4 = true := by decide +kernel
private theorem hosts7912 : run (FastHost.check) 7912 4 = true := by decide +kernel
private theorem hosts7916 : run (FastHost.check) 7916 4 = true := by decide +kernel
private theorem hosts7920 : run (FastHost.check) 7920 4 = true := by decide +kernel
private theorem hosts7924 : run (FastHost.check) 7924 4 = true := by decide +kernel
private theorem hosts7928 : run (FastHost.check) 7928 4 = true := by decide +kernel
private theorem hosts7932 : run (FastHost.check) 7932 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 7904 7936 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts7904) (sound hosts7908)) (join (sound hosts7912) (sound hosts7916))) (join (join (sound hosts7920) (sound hosts7924)) (join (sound hosts7928) (sound hosts7932)))) : Span (FastHost.check) 7904 7936) i lo hi
end TuranK4Minus.ClassChecks7.B247
