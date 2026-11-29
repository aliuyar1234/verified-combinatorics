import TuranK4Minus.Active5
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ActiveChecks7.B31
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem active992 : run (Active5.activityOK) 992 4 = true := by decide +kernel
private theorem active996 : run (Active5.activityOK) 996 4 = true := by decide +kernel
private theorem active1000 : run (Active5.activityOK) 1000 4 = true := by decide +kernel
private theorem active1004 : run (Active5.activityOK) 1004 4 = true := by decide +kernel
private theorem active1008 : run (Active5.activityOK) 1008 4 = true := by decide +kernel
private theorem active1012 : run (Active5.activityOK) 1012 4 = true := by decide +kernel
private theorem active1016 : run (Active5.activityOK) 1016 4 = true := by decide +kernel
private theorem active1020 : run (Active5.activityOK) 1020 4 = true := by decide +kernel
theorem active : Span (Active5.activityOK) 992 1024 := (join (join (join (sound active992) (sound active996)) (join (sound active1000) (sound active1004))) (join (join (sound active1008) (sound active1012)) (join (sound active1016) (sound active1020))))
end TuranK4Minus.ActiveChecks7.B31
