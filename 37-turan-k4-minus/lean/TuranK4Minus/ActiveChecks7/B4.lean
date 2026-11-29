import TuranK4Minus.Active5
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ActiveChecks7.B4
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem active128 : run (Active5.activityOK) 128 4 = true := by decide +kernel
private theorem active132 : run (Active5.activityOK) 132 4 = true := by decide +kernel
private theorem active136 : run (Active5.activityOK) 136 4 = true := by decide +kernel
private theorem active140 : run (Active5.activityOK) 140 4 = true := by decide +kernel
private theorem active144 : run (Active5.activityOK) 144 4 = true := by decide +kernel
private theorem active148 : run (Active5.activityOK) 148 4 = true := by decide +kernel
private theorem active152 : run (Active5.activityOK) 152 4 = true := by decide +kernel
private theorem active156 : run (Active5.activityOK) 156 4 = true := by decide +kernel
theorem active : Span (Active5.activityOK) 128 160 := (join (join (join (sound active128) (sound active132)) (join (sound active136) (sound active140))) (join (join (sound active144) (sound active148)) (join (sound active152) (sound active156))))
end TuranK4Minus.ActiveChecks7.B4
