import TuranK4Minus.Active5
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ActiveChecks7.B11
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem active352 : run (Active5.activityOK) 352 4 = true := by decide +kernel
private theorem active356 : run (Active5.activityOK) 356 4 = true := by decide +kernel
private theorem active360 : run (Active5.activityOK) 360 4 = true := by decide +kernel
private theorem active364 : run (Active5.activityOK) 364 4 = true := by decide +kernel
private theorem active368 : run (Active5.activityOK) 368 4 = true := by decide +kernel
private theorem active372 : run (Active5.activityOK) 372 4 = true := by decide +kernel
private theorem active376 : run (Active5.activityOK) 376 4 = true := by decide +kernel
private theorem active380 : run (Active5.activityOK) 380 4 = true := by decide +kernel
theorem active : Span (Active5.activityOK) 352 384 := (join (join (join (sound active352) (sound active356)) (join (sound active360) (sound active364))) (join (join (sound active368) (sound active372)) (join (sound active376) (sound active380))))
end TuranK4Minus.ActiveChecks7.B11
