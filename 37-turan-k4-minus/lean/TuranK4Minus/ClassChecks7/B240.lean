import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B240
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts7680 : run (FastHost.check) 7680 4 = true := by decide +kernel
private theorem hosts7684 : run (FastHost.check) 7684 4 = true := by decide +kernel
private theorem hosts7688 : run (FastHost.check) 7688 4 = true := by decide +kernel
private theorem hosts7692 : run (FastHost.check) 7692 4 = true := by decide +kernel
private theorem hosts7696 : run (FastHost.check) 7696 4 = true := by decide +kernel
private theorem hosts7700 : run (FastHost.check) 7700 4 = true := by decide +kernel
private theorem hosts7704 : run (FastHost.check) 7704 4 = true := by decide +kernel
private theorem hosts7708 : run (FastHost.check) 7708 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 7680 7712 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts7680) (sound hosts7684)) (join (sound hosts7688) (sound hosts7692))) (join (join (sound hosts7696) (sound hosts7700)) (join (sound hosts7704) (sound hosts7708)))) : Span (FastHost.check) 7680 7712) i lo hi
end TuranK4Minus.ClassChecks7.B240
