import TuranK4Minus.Active5
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ActiveChecks7.B14
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem active448 : run (Active5.activityOK) 448 4 = true := by decide +kernel
private theorem active452 : run (Active5.activityOK) 452 4 = true := by decide +kernel
private theorem active456 : run (Active5.activityOK) 456 4 = true := by decide +kernel
private theorem active460 : run (Active5.activityOK) 460 4 = true := by decide +kernel
private theorem active464 : run (Active5.activityOK) 464 4 = true := by decide +kernel
private theorem active468 : run (Active5.activityOK) 468 4 = true := by decide +kernel
private theorem active472 : run (Active5.activityOK) 472 4 = true := by decide +kernel
private theorem active476 : run (Active5.activityOK) 476 4 = true := by decide +kernel
theorem active : Span (Active5.activityOK) 448 480 := (join (join (join (sound active448) (sound active452)) (join (sound active456) (sound active460))) (join (join (sound active464) (sound active468)) (join (sound active472) (sound active476))))
end TuranK4Minus.ActiveChecks7.B14
