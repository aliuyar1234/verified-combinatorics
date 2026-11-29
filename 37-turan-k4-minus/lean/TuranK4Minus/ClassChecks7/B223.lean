import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B223
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts7136 : run (FastHost.check) 7136 4 = true := by decide +kernel
private theorem hosts7140 : run (FastHost.check) 7140 4 = true := by decide +kernel
private theorem hosts7144 : run (FastHost.check) 7144 4 = true := by decide +kernel
private theorem hosts7148 : run (FastHost.check) 7148 4 = true := by decide +kernel
private theorem hosts7152 : run (FastHost.check) 7152 4 = true := by decide +kernel
private theorem hosts7156 : run (FastHost.check) 7156 4 = true := by decide +kernel
private theorem hosts7160 : run (FastHost.check) 7160 4 = true := by decide +kernel
private theorem hosts7164 : run (FastHost.check) 7164 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 7136 7168 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts7136) (sound hosts7140)) (join (sound hosts7144) (sound hosts7148))) (join (join (sound hosts7152) (sound hosts7156)) (join (sound hosts7160) (sound hosts7164)))) : Span (FastHost.check) 7136 7168) i lo hi
end TuranK4Minus.ClassChecks7.B223
