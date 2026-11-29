import TuranK4Minus.ClassKernel7
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B20
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts640 : run (hostOK) 640 4 = true := by decide +kernel
private theorem hosts644 : run (hostOK) 644 4 = true := by decide +kernel
private theorem hosts648 : run (hostOK) 648 4 = true := by decide +kernel
private theorem hosts652 : run (hostOK) 652 4 = true := by decide +kernel
private theorem hosts656 : run (hostOK) 656 4 = true := by decide +kernel
private theorem hosts660 : run (hostOK) 660 4 = true := by decide +kernel
private theorem hosts664 : run (hostOK) 664 4 = true := by decide +kernel
private theorem hosts668 : run (hostOK) 668 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 640 672 := (join (join (join (sound hosts640) (sound hosts644)) (join (sound hosts648) (sound hosts652))) (join (join (sound hosts656) (sound hosts660)) (join (sound hosts664) (sound hosts668))))
end TuranK4Minus.ClassChecks7.B20
