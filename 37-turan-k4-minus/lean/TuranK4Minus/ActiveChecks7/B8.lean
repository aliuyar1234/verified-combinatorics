import TuranK4Minus.Active5
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ActiveChecks7.B8
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem active256 : run (Active5.activityOK) 256 4 = true := by decide +kernel
private theorem active260 : run (Active5.activityOK) 260 4 = true := by decide +kernel
private theorem active264 : run (Active5.activityOK) 264 4 = true := by decide +kernel
private theorem active268 : run (Active5.activityOK) 268 4 = true := by decide +kernel
private theorem active272 : run (Active5.activityOK) 272 4 = true := by decide +kernel
private theorem active276 : run (Active5.activityOK) 276 4 = true := by decide +kernel
private theorem active280 : run (Active5.activityOK) 280 4 = true := by decide +kernel
private theorem active284 : run (Active5.activityOK) 284 4 = true := by decide +kernel
theorem active : Span (Active5.activityOK) 256 288 := (join (join (join (sound active256) (sound active260)) (join (sound active264) (sound active268))) (join (join (sound active272) (sound active276)) (join (sound active280) (sound active284))))
end TuranK4Minus.ActiveChecks7.B8
