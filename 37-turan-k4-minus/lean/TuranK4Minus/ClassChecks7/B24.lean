import TuranK4Minus.ClassKernel7
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B24
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts768 : run (hostOK) 768 4 = true := by decide +kernel
private theorem hosts772 : run (hostOK) 772 4 = true := by decide +kernel
private theorem hosts776 : run (hostOK) 776 4 = true := by decide +kernel
private theorem hosts780 : run (hostOK) 780 4 = true := by decide +kernel
private theorem hosts784 : run (hostOK) 784 4 = true := by decide +kernel
private theorem hosts788 : run (hostOK) 788 4 = true := by decide +kernel
private theorem hosts792 : run (hostOK) 792 4 = true := by decide +kernel
private theorem hosts796 : run (hostOK) 796 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 768 800 := (join (join (join (sound hosts768) (sound hosts772)) (join (sound hosts776) (sound hosts780))) (join (join (sound hosts784) (sound hosts788)) (join (sound hosts792) (sound hosts796))))
end TuranK4Minus.ClassChecks7.B24
