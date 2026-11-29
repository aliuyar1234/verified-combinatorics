import TuranK4Minus.Active5
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ActiveChecks7.B20
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem active640 : run (Active5.activityOK) 640 4 = true := by decide +kernel
private theorem active644 : run (Active5.activityOK) 644 4 = true := by decide +kernel
private theorem active648 : run (Active5.activityOK) 648 4 = true := by decide +kernel
private theorem active652 : run (Active5.activityOK) 652 4 = true := by decide +kernel
private theorem active656 : run (Active5.activityOK) 656 4 = true := by decide +kernel
private theorem active660 : run (Active5.activityOK) 660 4 = true := by decide +kernel
private theorem active664 : run (Active5.activityOK) 664 4 = true := by decide +kernel
private theorem active668 : run (Active5.activityOK) 668 4 = true := by decide +kernel
theorem active : Span (Active5.activityOK) 640 672 := (join (join (join (sound active640) (sound active644)) (join (sound active648) (sound active652))) (join (join (sound active656) (sound active660)) (join (sound active664) (sound active668))))
end TuranK4Minus.ActiveChecks7.B20
