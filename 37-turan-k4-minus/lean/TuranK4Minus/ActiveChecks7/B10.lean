import TuranK4Minus.Active5
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ActiveChecks7.B10
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem active320 : run (Active5.activityOK) 320 4 = true := by decide +kernel
private theorem active324 : run (Active5.activityOK) 324 4 = true := by decide +kernel
private theorem active328 : run (Active5.activityOK) 328 4 = true := by decide +kernel
private theorem active332 : run (Active5.activityOK) 332 4 = true := by decide +kernel
private theorem active336 : run (Active5.activityOK) 336 4 = true := by decide +kernel
private theorem active340 : run (Active5.activityOK) 340 4 = true := by decide +kernel
private theorem active344 : run (Active5.activityOK) 344 4 = true := by decide +kernel
private theorem active348 : run (Active5.activityOK) 348 4 = true := by decide +kernel
theorem active : Span (Active5.activityOK) 320 352 := (join (join (join (sound active320) (sound active324)) (join (sound active328) (sound active332))) (join (join (sound active336) (sound active340)) (join (sound active344) (sound active348))))
end TuranK4Minus.ActiveChecks7.B10
