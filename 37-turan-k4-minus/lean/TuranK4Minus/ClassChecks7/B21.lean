import TuranK4Minus.ClassKernel7
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B21
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts672 : run (hostOK) 672 4 = true := by decide +kernel
private theorem hosts676 : run (hostOK) 676 4 = true := by decide +kernel
private theorem hosts680 : run (hostOK) 680 4 = true := by decide +kernel
private theorem hosts684 : run (hostOK) 684 4 = true := by decide +kernel
private theorem hosts688 : run (hostOK) 688 4 = true := by decide +kernel
private theorem hosts692 : run (hostOK) 692 4 = true := by decide +kernel
private theorem hosts696 : run (hostOK) 696 4 = true := by decide +kernel
private theorem hosts700 : run (hostOK) 700 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 672 704 := (join (join (join (sound hosts672) (sound hosts676)) (join (sound hosts680) (sound hosts684))) (join (join (sound hosts688) (sound hosts692)) (join (sound hosts696) (sound hosts700))))
end TuranK4Minus.ClassChecks7.B21
