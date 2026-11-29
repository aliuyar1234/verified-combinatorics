import TuranK4Minus.Active5
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ActiveChecks7.B7
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem active224 : run (Active5.activityOK) 224 4 = true := by decide +kernel
private theorem active228 : run (Active5.activityOK) 228 4 = true := by decide +kernel
private theorem active232 : run (Active5.activityOK) 232 4 = true := by decide +kernel
private theorem active236 : run (Active5.activityOK) 236 4 = true := by decide +kernel
private theorem active240 : run (Active5.activityOK) 240 4 = true := by decide +kernel
private theorem active244 : run (Active5.activityOK) 244 4 = true := by decide +kernel
private theorem active248 : run (Active5.activityOK) 248 4 = true := by decide +kernel
private theorem active252 : run (Active5.activityOK) 252 4 = true := by decide +kernel
theorem active : Span (Active5.activityOK) 224 256 := (join (join (join (sound active224) (sound active228)) (join (sound active232) (sound active236))) (join (join (sound active240) (sound active244)) (join (sound active248) (sound active252))))
end TuranK4Minus.ActiveChecks7.B7
