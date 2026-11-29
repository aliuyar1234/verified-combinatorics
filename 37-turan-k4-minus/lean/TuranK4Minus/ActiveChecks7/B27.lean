import TuranK4Minus.Active5
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ActiveChecks7.B27
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem active864 : run (Active5.activityOK) 864 4 = true := by decide +kernel
private theorem active868 : run (Active5.activityOK) 868 4 = true := by decide +kernel
private theorem active872 : run (Active5.activityOK) 872 4 = true := by decide +kernel
private theorem active876 : run (Active5.activityOK) 876 4 = true := by decide +kernel
private theorem active880 : run (Active5.activityOK) 880 4 = true := by decide +kernel
private theorem active884 : run (Active5.activityOK) 884 4 = true := by decide +kernel
private theorem active888 : run (Active5.activityOK) 888 4 = true := by decide +kernel
private theorem active892 : run (Active5.activityOK) 892 4 = true := by decide +kernel
theorem active : Span (Active5.activityOK) 864 896 := (join (join (join (sound active864) (sound active868)) (join (sound active872) (sound active876))) (join (join (sound active880) (sound active884)) (join (sound active888) (sound active892))))
end TuranK4Minus.ActiveChecks7.B27
