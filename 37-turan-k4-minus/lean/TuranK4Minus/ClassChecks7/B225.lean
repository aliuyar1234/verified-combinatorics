import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B225
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts7200 : run (FastHost.check) 7200 4 = true := by decide +kernel
private theorem hosts7204 : run (FastHost.check) 7204 4 = true := by decide +kernel
private theorem hosts7208 : run (FastHost.check) 7208 4 = true := by decide +kernel
private theorem hosts7212 : run (FastHost.check) 7212 4 = true := by decide +kernel
private theorem hosts7216 : run (FastHost.check) 7216 4 = true := by decide +kernel
private theorem hosts7220 : run (FastHost.check) 7220 4 = true := by decide +kernel
private theorem hosts7224 : run (FastHost.check) 7224 4 = true := by decide +kernel
private theorem hosts7228 : run (FastHost.check) 7228 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 7200 7232 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts7200) (sound hosts7204)) (join (sound hosts7208) (sound hosts7212))) (join (join (sound hosts7216) (sound hosts7220)) (join (sound hosts7224) (sound hosts7228)))) : Span (FastHost.check) 7200 7232) i lo hi
end TuranK4Minus.ClassChecks7.B225
