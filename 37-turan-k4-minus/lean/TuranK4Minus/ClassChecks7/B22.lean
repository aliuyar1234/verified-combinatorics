import TuranK4Minus.ClassKernel7
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B22
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts704 : run (hostOK) 704 4 = true := by decide +kernel
private theorem hosts708 : run (hostOK) 708 4 = true := by decide +kernel
private theorem hosts712 : run (hostOK) 712 4 = true := by decide +kernel
private theorem hosts716 : run (hostOK) 716 4 = true := by decide +kernel
private theorem hosts720 : run (hostOK) 720 4 = true := by decide +kernel
private theorem hosts724 : run (hostOK) 724 4 = true := by decide +kernel
private theorem hosts728 : run (hostOK) 728 4 = true := by decide +kernel
private theorem hosts732 : run (hostOK) 732 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 704 736 := (join (join (join (sound hosts704) (sound hosts708)) (join (sound hosts712) (sound hosts716))) (join (join (sound hosts720) (sound hosts724)) (join (sound hosts728) (sound hosts732))))
end TuranK4Minus.ClassChecks7.B22
