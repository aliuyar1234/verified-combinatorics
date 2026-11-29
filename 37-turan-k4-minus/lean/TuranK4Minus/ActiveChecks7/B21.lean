import TuranK4Minus.Active5
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ActiveChecks7.B21
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem active672 : run (Active5.activityOK) 672 4 = true := by decide +kernel
private theorem active676 : run (Active5.activityOK) 676 4 = true := by decide +kernel
private theorem active680 : run (Active5.activityOK) 680 4 = true := by decide +kernel
private theorem active684 : run (Active5.activityOK) 684 4 = true := by decide +kernel
private theorem active688 : run (Active5.activityOK) 688 4 = true := by decide +kernel
private theorem active692 : run (Active5.activityOK) 692 4 = true := by decide +kernel
private theorem active696 : run (Active5.activityOK) 696 4 = true := by decide +kernel
private theorem active700 : run (Active5.activityOK) 700 4 = true := by decide +kernel
theorem active : Span (Active5.activityOK) 672 704 := (join (join (join (sound active672) (sound active676)) (join (sound active680) (sound active684))) (join (join (sound active688) (sound active692)) (join (sound active696) (sound active700))))
end TuranK4Minus.ActiveChecks7.B21
