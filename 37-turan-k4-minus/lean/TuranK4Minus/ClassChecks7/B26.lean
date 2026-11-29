import TuranK4Minus.ClassKernel7
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B26
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts832 : run (hostOK) 832 4 = true := by decide +kernel
private theorem hosts836 : run (hostOK) 836 4 = true := by decide +kernel
private theorem hosts840 : run (hostOK) 840 4 = true := by decide +kernel
private theorem hosts844 : run (hostOK) 844 4 = true := by decide +kernel
private theorem hosts848 : run (hostOK) 848 4 = true := by decide +kernel
private theorem hosts852 : run (hostOK) 852 4 = true := by decide +kernel
private theorem hosts856 : run (hostOK) 856 4 = true := by decide +kernel
private theorem hosts860 : run (hostOK) 860 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 832 864 := (join (join (join (sound hosts832) (sound hosts836)) (join (sound hosts840) (sound hosts844))) (join (join (sound hosts848) (sound hosts852)) (join (sound hosts856) (sound hosts860))))
end TuranK4Minus.ClassChecks7.B26
