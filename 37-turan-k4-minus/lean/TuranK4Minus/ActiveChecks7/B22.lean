import TuranK4Minus.Active5
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ActiveChecks7.B22
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem active704 : run (Active5.activityOK) 704 4 = true := by decide +kernel
private theorem active708 : run (Active5.activityOK) 708 4 = true := by decide +kernel
private theorem active712 : run (Active5.activityOK) 712 4 = true := by decide +kernel
private theorem active716 : run (Active5.activityOK) 716 4 = true := by decide +kernel
private theorem active720 : run (Active5.activityOK) 720 4 = true := by decide +kernel
private theorem active724 : run (Active5.activityOK) 724 4 = true := by decide +kernel
private theorem active728 : run (Active5.activityOK) 728 4 = true := by decide +kernel
private theorem active732 : run (Active5.activityOK) 732 4 = true := by decide +kernel
theorem active : Span (Active5.activityOK) 704 736 := (join (join (join (sound active704) (sound active708)) (join (sound active712) (sound active716))) (join (join (sound active720) (sound active724)) (join (sound active728) (sound active732))))
end TuranK4Minus.ActiveChecks7.B22
