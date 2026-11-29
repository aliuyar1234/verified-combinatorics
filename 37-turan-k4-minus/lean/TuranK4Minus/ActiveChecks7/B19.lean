import TuranK4Minus.Active5
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ActiveChecks7.B19
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem active608 : run (Active5.activityOK) 608 4 = true := by decide +kernel
private theorem active612 : run (Active5.activityOK) 612 4 = true := by decide +kernel
private theorem active616 : run (Active5.activityOK) 616 4 = true := by decide +kernel
private theorem active620 : run (Active5.activityOK) 620 4 = true := by decide +kernel
private theorem active624 : run (Active5.activityOK) 624 4 = true := by decide +kernel
private theorem active628 : run (Active5.activityOK) 628 4 = true := by decide +kernel
private theorem active632 : run (Active5.activityOK) 632 4 = true := by decide +kernel
private theorem active636 : run (Active5.activityOK) 636 4 = true := by decide +kernel
theorem active : Span (Active5.activityOK) 608 640 := (join (join (join (sound active608) (sound active612)) (join (sound active616) (sound active620))) (join (join (sound active624) (sound active628)) (join (sound active632) (sound active636))))
end TuranK4Minus.ActiveChecks7.B19
