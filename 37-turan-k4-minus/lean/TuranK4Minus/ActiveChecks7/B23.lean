import TuranK4Minus.Active5
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ActiveChecks7.B23
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem active736 : run (Active5.activityOK) 736 4 = true := by decide +kernel
private theorem active740 : run (Active5.activityOK) 740 4 = true := by decide +kernel
private theorem active744 : run (Active5.activityOK) 744 4 = true := by decide +kernel
private theorem active748 : run (Active5.activityOK) 748 4 = true := by decide +kernel
private theorem active752 : run (Active5.activityOK) 752 4 = true := by decide +kernel
private theorem active756 : run (Active5.activityOK) 756 4 = true := by decide +kernel
private theorem active760 : run (Active5.activityOK) 760 4 = true := by decide +kernel
private theorem active764 : run (Active5.activityOK) 764 4 = true := by decide +kernel
theorem active : Span (Active5.activityOK) 736 768 := (join (join (join (sound active736) (sound active740)) (join (sound active744) (sound active748))) (join (join (sound active752) (sound active756)) (join (sound active760) (sound active764))))
end TuranK4Minus.ActiveChecks7.B23
