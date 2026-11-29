import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B209
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts6688 : run (FastHost.check) 6688 4 = true := by decide +kernel
private theorem hosts6692 : run (FastHost.check) 6692 4 = true := by decide +kernel
private theorem hosts6696 : run (FastHost.check) 6696 4 = true := by decide +kernel
private theorem hosts6700 : run (FastHost.check) 6700 4 = true := by decide +kernel
private theorem hosts6704 : run (FastHost.check) 6704 4 = true := by decide +kernel
private theorem hosts6708 : run (FastHost.check) 6708 4 = true := by decide +kernel
private theorem hosts6712 : run (FastHost.check) 6712 4 = true := by decide +kernel
private theorem hosts6716 : run (FastHost.check) 6716 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 6688 6720 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts6688) (sound hosts6692)) (join (sound hosts6696) (sound hosts6700))) (join (join (sound hosts6704) (sound hosts6708)) (join (sound hosts6712) (sound hosts6716)))) : Span (FastHost.check) 6688 6720) i lo hi
end TuranK4Minus.ClassChecks7.B209
