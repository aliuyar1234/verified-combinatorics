import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B178
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts5696 : run (FastHost.check) 5696 4 = true := by decide +kernel
private theorem hosts5700 : run (FastHost.check) 5700 4 = true := by decide +kernel
private theorem hosts5704 : run (FastHost.check) 5704 4 = true := by decide +kernel
private theorem hosts5708 : run (FastHost.check) 5708 4 = true := by decide +kernel
private theorem hosts5712 : run (FastHost.check) 5712 4 = true := by decide +kernel
private theorem hosts5716 : run (FastHost.check) 5716 4 = true := by decide +kernel
private theorem hosts5720 : run (FastHost.check) 5720 4 = true := by decide +kernel
private theorem hosts5724 : run (FastHost.check) 5724 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 5696 5728 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts5696) (sound hosts5700)) (join (sound hosts5704) (sound hosts5708))) (join (join (sound hosts5712) (sound hosts5716)) (join (sound hosts5720) (sound hosts5724)))) : Span (FastHost.check) 5696 5728) i lo hi
end TuranK4Minus.ClassChecks7.B178
