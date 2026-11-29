import TuranK4Minus.Active5
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ActiveChecks7.B2
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem active64 : run (Active5.activityOK) 64 4 = true := by decide +kernel
private theorem active68 : run (Active5.activityOK) 68 4 = true := by decide +kernel
private theorem active72 : run (Active5.activityOK) 72 4 = true := by decide +kernel
private theorem active76 : run (Active5.activityOK) 76 4 = true := by decide +kernel
private theorem active80 : run (Active5.activityOK) 80 4 = true := by decide +kernel
private theorem active84 : run (Active5.activityOK) 84 4 = true := by decide +kernel
private theorem active88 : run (Active5.activityOK) 88 4 = true := by decide +kernel
private theorem active92 : run (Active5.activityOK) 92 4 = true := by decide +kernel
theorem active : Span (Active5.activityOK) 64 96 := (join (join (join (sound active64) (sound active68)) (join (sound active72) (sound active76))) (join (join (sound active80) (sound active84)) (join (sound active88) (sound active92))))
end TuranK4Minus.ActiveChecks7.B2
