import TuranK4Minus.Active5
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ActiveChecks7.B25
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem active800 : run (Active5.activityOK) 800 4 = true := by decide +kernel
private theorem active804 : run (Active5.activityOK) 804 4 = true := by decide +kernel
private theorem active808 : run (Active5.activityOK) 808 4 = true := by decide +kernel
private theorem active812 : run (Active5.activityOK) 812 4 = true := by decide +kernel
private theorem active816 : run (Active5.activityOK) 816 4 = true := by decide +kernel
private theorem active820 : run (Active5.activityOK) 820 4 = true := by decide +kernel
private theorem active824 : run (Active5.activityOK) 824 4 = true := by decide +kernel
private theorem active828 : run (Active5.activityOK) 828 4 = true := by decide +kernel
theorem active : Span (Active5.activityOK) 800 832 := (join (join (join (sound active800) (sound active804)) (join (sound active808) (sound active812))) (join (join (sound active816) (sound active820)) (join (sound active824) (sound active828))))
end TuranK4Minus.ActiveChecks7.B25
