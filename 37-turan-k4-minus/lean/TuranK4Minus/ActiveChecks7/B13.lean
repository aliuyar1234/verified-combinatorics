import TuranK4Minus.Active5
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ActiveChecks7.B13
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem active416 : run (Active5.activityOK) 416 4 = true := by decide +kernel
private theorem active420 : run (Active5.activityOK) 420 4 = true := by decide +kernel
private theorem active424 : run (Active5.activityOK) 424 4 = true := by decide +kernel
private theorem active428 : run (Active5.activityOK) 428 4 = true := by decide +kernel
private theorem active432 : run (Active5.activityOK) 432 4 = true := by decide +kernel
private theorem active436 : run (Active5.activityOK) 436 4 = true := by decide +kernel
private theorem active440 : run (Active5.activityOK) 440 4 = true := by decide +kernel
private theorem active444 : run (Active5.activityOK) 444 4 = true := by decide +kernel
theorem active : Span (Active5.activityOK) 416 448 := (join (join (join (sound active416) (sound active420)) (join (sound active424) (sound active428))) (join (join (sound active432) (sound active436)) (join (sound active440) (sound active444))))
end TuranK4Minus.ActiveChecks7.B13
