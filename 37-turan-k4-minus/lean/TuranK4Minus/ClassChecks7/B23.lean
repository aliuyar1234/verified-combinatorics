import TuranK4Minus.ClassKernel7
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B23
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts736 : run (hostOK) 736 4 = true := by decide +kernel
private theorem hosts740 : run (hostOK) 740 4 = true := by decide +kernel
private theorem hosts744 : run (hostOK) 744 4 = true := by decide +kernel
private theorem hosts748 : run (hostOK) 748 4 = true := by decide +kernel
private theorem hosts752 : run (hostOK) 752 4 = true := by decide +kernel
private theorem hosts756 : run (hostOK) 756 4 = true := by decide +kernel
private theorem hosts760 : run (hostOK) 760 4 = true := by decide +kernel
private theorem hosts764 : run (hostOK) 764 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 736 768 := (join (join (join (sound hosts736) (sound hosts740)) (join (sound hosts744) (sound hosts748))) (join (join (sound hosts752) (sound hosts756)) (join (sound hosts760) (sound hosts764))))
end TuranK4Minus.ClassChecks7.B23
