import TuranK4Minus.ClassKernel7
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B27
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts864 : run (hostOK) 864 4 = true := by decide +kernel
private theorem hosts868 : run (hostOK) 868 4 = true := by decide +kernel
private theorem hosts872 : run (hostOK) 872 4 = true := by decide +kernel
private theorem hosts876 : run (hostOK) 876 4 = true := by decide +kernel
private theorem hosts880 : run (hostOK) 880 4 = true := by decide +kernel
private theorem hosts884 : run (hostOK) 884 4 = true := by decide +kernel
private theorem hosts888 : run (hostOK) 888 4 = true := by decide +kernel
private theorem hosts892 : run (hostOK) 892 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 864 896 := (join (join (join (sound hosts864) (sound hosts868)) (join (sound hosts872) (sound hosts876))) (join (join (sound hosts880) (sound hosts884)) (join (sound hosts888) (sound hosts892))))
end TuranK4Minus.ClassChecks7.B27
