import TuranK4Minus.Active5
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ActiveChecks7.B12
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem active384 : run (Active5.activityOK) 384 4 = true := by decide +kernel
private theorem active388 : run (Active5.activityOK) 388 4 = true := by decide +kernel
private theorem active392 : run (Active5.activityOK) 392 4 = true := by decide +kernel
private theorem active396 : run (Active5.activityOK) 396 4 = true := by decide +kernel
private theorem active400 : run (Active5.activityOK) 400 4 = true := by decide +kernel
private theorem active404 : run (Active5.activityOK) 404 4 = true := by decide +kernel
private theorem active408 : run (Active5.activityOK) 408 4 = true := by decide +kernel
private theorem active412 : run (Active5.activityOK) 412 4 = true := by decide +kernel
theorem active : Span (Active5.activityOK) 384 416 := (join (join (join (sound active384) (sound active388)) (join (sound active392) (sound active396))) (join (join (sound active400) (sound active404)) (join (sound active408) (sound active412))))
end TuranK4Minus.ActiveChecks7.B12
