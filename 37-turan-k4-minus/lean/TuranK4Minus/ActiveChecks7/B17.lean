import TuranK4Minus.Active5
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ActiveChecks7.B17
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem active544 : run (Active5.activityOK) 544 4 = true := by decide +kernel
private theorem active548 : run (Active5.activityOK) 548 4 = true := by decide +kernel
private theorem active552 : run (Active5.activityOK) 552 4 = true := by decide +kernel
private theorem active556 : run (Active5.activityOK) 556 4 = true := by decide +kernel
private theorem active560 : run (Active5.activityOK) 560 4 = true := by decide +kernel
private theorem active564 : run (Active5.activityOK) 564 4 = true := by decide +kernel
private theorem active568 : run (Active5.activityOK) 568 4 = true := by decide +kernel
private theorem active572 : run (Active5.activityOK) 572 4 = true := by decide +kernel
theorem active : Span (Active5.activityOK) 544 576 := (join (join (join (sound active544) (sound active548)) (join (sound active552) (sound active556))) (join (join (sound active560) (sound active564)) (join (sound active568) (sound active572))))
end TuranK4Minus.ActiveChecks7.B17
