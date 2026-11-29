import TuranK4Minus.Active5
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ActiveChecks7.B24
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem active768 : run (Active5.activityOK) 768 4 = true := by decide +kernel
private theorem active772 : run (Active5.activityOK) 772 4 = true := by decide +kernel
private theorem active776 : run (Active5.activityOK) 776 4 = true := by decide +kernel
private theorem active780 : run (Active5.activityOK) 780 4 = true := by decide +kernel
private theorem active784 : run (Active5.activityOK) 784 4 = true := by decide +kernel
private theorem active788 : run (Active5.activityOK) 788 4 = true := by decide +kernel
private theorem active792 : run (Active5.activityOK) 792 4 = true := by decide +kernel
private theorem active796 : run (Active5.activityOK) 796 4 = true := by decide +kernel
theorem active : Span (Active5.activityOK) 768 800 := (join (join (join (sound active768) (sound active772)) (join (sound active776) (sound active780))) (join (join (sound active784) (sound active788)) (join (sound active792) (sound active796))))
end TuranK4Minus.ActiveChecks7.B24
