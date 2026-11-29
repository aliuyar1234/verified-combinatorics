import TuranK4Minus.Active5
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ActiveChecks7.B16
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem active512 : run (Active5.activityOK) 512 4 = true := by decide +kernel
private theorem active516 : run (Active5.activityOK) 516 4 = true := by decide +kernel
private theorem active520 : run (Active5.activityOK) 520 4 = true := by decide +kernel
private theorem active524 : run (Active5.activityOK) 524 4 = true := by decide +kernel
private theorem active528 : run (Active5.activityOK) 528 4 = true := by decide +kernel
private theorem active532 : run (Active5.activityOK) 532 4 = true := by decide +kernel
private theorem active536 : run (Active5.activityOK) 536 4 = true := by decide +kernel
private theorem active540 : run (Active5.activityOK) 540 4 = true := by decide +kernel
theorem active : Span (Active5.activityOK) 512 544 := (join (join (join (sound active512) (sound active516)) (join (sound active520) (sound active524))) (join (join (sound active528) (sound active532)) (join (sound active536) (sound active540))))
end TuranK4Minus.ActiveChecks7.B16
