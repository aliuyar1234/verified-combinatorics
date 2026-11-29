import TuranK4Minus.Active5
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ActiveChecks7.B0
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem active0 : run (Active5.activityOK) 0 4 = true := by decide +kernel
private theorem active4 : run (Active5.activityOK) 4 4 = true := by decide +kernel
private theorem active8 : run (Active5.activityOK) 8 4 = true := by decide +kernel
private theorem active12 : run (Active5.activityOK) 12 4 = true := by decide +kernel
private theorem active16 : run (Active5.activityOK) 16 4 = true := by decide +kernel
private theorem active20 : run (Active5.activityOK) 20 4 = true := by decide +kernel
private theorem active24 : run (Active5.activityOK) 24 4 = true := by decide +kernel
private theorem active28 : run (Active5.activityOK) 28 4 = true := by decide +kernel
theorem active : Span (Active5.activityOK) 0 32 := (join (join (join (sound active0) (sound active4)) (join (sound active8) (sound active12))) (join (join (sound active16) (sound active20)) (join (sound active24) (sound active28))))
end TuranK4Minus.ActiveChecks7.B0
