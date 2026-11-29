import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B222
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts7104 : run (FastHost.check) 7104 4 = true := by decide +kernel
private theorem hosts7108 : run (FastHost.check) 7108 4 = true := by decide +kernel
private theorem hosts7112 : run (FastHost.check) 7112 4 = true := by decide +kernel
private theorem hosts7116 : run (FastHost.check) 7116 4 = true := by decide +kernel
private theorem hosts7120 : run (FastHost.check) 7120 4 = true := by decide +kernel
private theorem hosts7124 : run (FastHost.check) 7124 4 = true := by decide +kernel
private theorem hosts7128 : run (FastHost.check) 7128 4 = true := by decide +kernel
private theorem hosts7132 : run (FastHost.check) 7132 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 7104 7136 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts7104) (sound hosts7108)) (join (sound hosts7112) (sound hosts7116))) (join (join (sound hosts7120) (sound hosts7124)) (join (sound hosts7128) (sound hosts7132)))) : Span (FastHost.check) 7104 7136) i lo hi
end TuranK4Minus.ClassChecks7.B222
