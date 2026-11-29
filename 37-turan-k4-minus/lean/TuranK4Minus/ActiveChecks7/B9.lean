import TuranK4Minus.Active5
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ActiveChecks7.B9
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem active288 : run (Active5.activityOK) 288 4 = true := by decide +kernel
private theorem active292 : run (Active5.activityOK) 292 4 = true := by decide +kernel
private theorem active296 : run (Active5.activityOK) 296 4 = true := by decide +kernel
private theorem active300 : run (Active5.activityOK) 300 4 = true := by decide +kernel
private theorem active304 : run (Active5.activityOK) 304 4 = true := by decide +kernel
private theorem active308 : run (Active5.activityOK) 308 4 = true := by decide +kernel
private theorem active312 : run (Active5.activityOK) 312 4 = true := by decide +kernel
private theorem active316 : run (Active5.activityOK) 316 4 = true := by decide +kernel
theorem active : Span (Active5.activityOK) 288 320 := (join (join (join (sound active288) (sound active292)) (join (sound active296) (sound active300))) (join (join (sound active304) (sound active308)) (join (sound active312) (sound active316))))
end TuranK4Minus.ActiveChecks7.B9
