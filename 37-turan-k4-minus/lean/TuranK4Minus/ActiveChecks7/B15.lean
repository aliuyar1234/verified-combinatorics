import TuranK4Minus.Active5
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ActiveChecks7.B15
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem active480 : run (Active5.activityOK) 480 4 = true := by decide +kernel
private theorem active484 : run (Active5.activityOK) 484 4 = true := by decide +kernel
private theorem active488 : run (Active5.activityOK) 488 4 = true := by decide +kernel
private theorem active492 : run (Active5.activityOK) 492 4 = true := by decide +kernel
private theorem active496 : run (Active5.activityOK) 496 4 = true := by decide +kernel
private theorem active500 : run (Active5.activityOK) 500 4 = true := by decide +kernel
private theorem active504 : run (Active5.activityOK) 504 4 = true := by decide +kernel
private theorem active508 : run (Active5.activityOK) 508 4 = true := by decide +kernel
theorem active : Span (Active5.activityOK) 480 512 := (join (join (join (sound active480) (sound active484)) (join (sound active488) (sound active492))) (join (join (sound active496) (sound active500)) (join (sound active504) (sound active508))))
end TuranK4Minus.ActiveChecks7.B15
