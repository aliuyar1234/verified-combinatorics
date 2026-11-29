import TuranK4Minus.Active5
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ActiveChecks7.B3
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem active96 : run (Active5.activityOK) 96 4 = true := by decide +kernel
private theorem active100 : run (Active5.activityOK) 100 4 = true := by decide +kernel
private theorem active104 : run (Active5.activityOK) 104 4 = true := by decide +kernel
private theorem active108 : run (Active5.activityOK) 108 4 = true := by decide +kernel
private theorem active112 : run (Active5.activityOK) 112 4 = true := by decide +kernel
private theorem active116 : run (Active5.activityOK) 116 4 = true := by decide +kernel
private theorem active120 : run (Active5.activityOK) 120 4 = true := by decide +kernel
private theorem active124 : run (Active5.activityOK) 124 4 = true := by decide +kernel
theorem active : Span (Active5.activityOK) 96 128 := (join (join (join (sound active96) (sound active100)) (join (sound active104) (sound active108))) (join (join (sound active112) (sound active116)) (join (sound active120) (sound active124))))
end TuranK4Minus.ActiveChecks7.B3
