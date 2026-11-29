import TuranK4Minus.Active5
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ActiveChecks7.B18
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem active576 : run (Active5.activityOK) 576 4 = true := by decide +kernel
private theorem active580 : run (Active5.activityOK) 580 4 = true := by decide +kernel
private theorem active584 : run (Active5.activityOK) 584 4 = true := by decide +kernel
private theorem active588 : run (Active5.activityOK) 588 4 = true := by decide +kernel
private theorem active592 : run (Active5.activityOK) 592 4 = true := by decide +kernel
private theorem active596 : run (Active5.activityOK) 596 4 = true := by decide +kernel
private theorem active600 : run (Active5.activityOK) 600 4 = true := by decide +kernel
private theorem active604 : run (Active5.activityOK) 604 4 = true := by decide +kernel
theorem active : Span (Active5.activityOK) 576 608 := (join (join (join (sound active576) (sound active580)) (join (sound active584) (sound active588))) (join (join (sound active592) (sound active596)) (join (sound active600) (sound active604))))
end TuranK4Minus.ActiveChecks7.B18
