import TuranK4Minus.Active5
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ActiveChecks7.B5
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem active160 : run (Active5.activityOK) 160 4 = true := by decide +kernel
private theorem active164 : run (Active5.activityOK) 164 4 = true := by decide +kernel
private theorem active168 : run (Active5.activityOK) 168 4 = true := by decide +kernel
private theorem active172 : run (Active5.activityOK) 172 4 = true := by decide +kernel
private theorem active176 : run (Active5.activityOK) 176 4 = true := by decide +kernel
private theorem active180 : run (Active5.activityOK) 180 4 = true := by decide +kernel
private theorem active184 : run (Active5.activityOK) 184 4 = true := by decide +kernel
private theorem active188 : run (Active5.activityOK) 188 4 = true := by decide +kernel
theorem active : Span (Active5.activityOK) 160 192 := (join (join (join (sound active160) (sound active164)) (join (sound active168) (sound active172))) (join (join (sound active176) (sound active180)) (join (sound active184) (sound active188))))
end TuranK4Minus.ActiveChecks7.B5
