import TuranK4Minus.Active5
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ActiveChecks7.B1
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem active32 : run (Active5.activityOK) 32 4 = true := by decide +kernel
private theorem active36 : run (Active5.activityOK) 36 4 = true := by decide +kernel
private theorem active40 : run (Active5.activityOK) 40 4 = true := by decide +kernel
private theorem active44 : run (Active5.activityOK) 44 4 = true := by decide +kernel
private theorem active48 : run (Active5.activityOK) 48 4 = true := by decide +kernel
private theorem active52 : run (Active5.activityOK) 52 4 = true := by decide +kernel
private theorem active56 : run (Active5.activityOK) 56 4 = true := by decide +kernel
private theorem active60 : run (Active5.activityOK) 60 4 = true := by decide +kernel
theorem active : Span (Active5.activityOK) 32 64 := (join (join (join (sound active32) (sound active36)) (join (sound active40) (sound active44))) (join (join (sound active48) (sound active52)) (join (sound active56) (sound active60))))
end TuranK4Minus.ActiveChecks7.B1
