import TuranK4Minus.Active5
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ActiveChecks7.B6
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem active192 : run (Active5.activityOK) 192 4 = true := by decide +kernel
private theorem active196 : run (Active5.activityOK) 196 4 = true := by decide +kernel
private theorem active200 : run (Active5.activityOK) 200 4 = true := by decide +kernel
private theorem active204 : run (Active5.activityOK) 204 4 = true := by decide +kernel
private theorem active208 : run (Active5.activityOK) 208 4 = true := by decide +kernel
private theorem active212 : run (Active5.activityOK) 212 4 = true := by decide +kernel
private theorem active216 : run (Active5.activityOK) 216 4 = true := by decide +kernel
private theorem active220 : run (Active5.activityOK) 220 4 = true := by decide +kernel
theorem active : Span (Active5.activityOK) 192 224 := (join (join (join (sound active192) (sound active196)) (join (sound active200) (sound active204))) (join (join (sound active208) (sound active212)) (join (sound active216) (sound active220))))
end TuranK4Minus.ActiveChecks7.B6
