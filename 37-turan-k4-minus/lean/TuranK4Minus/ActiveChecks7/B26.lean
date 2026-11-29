import TuranK4Minus.Active5
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ActiveChecks7.B26
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem active832 : run (Active5.activityOK) 832 4 = true := by decide +kernel
private theorem active836 : run (Active5.activityOK) 836 4 = true := by decide +kernel
private theorem active840 : run (Active5.activityOK) 840 4 = true := by decide +kernel
private theorem active844 : run (Active5.activityOK) 844 4 = true := by decide +kernel
private theorem active848 : run (Active5.activityOK) 848 4 = true := by decide +kernel
private theorem active852 : run (Active5.activityOK) 852 4 = true := by decide +kernel
private theorem active856 : run (Active5.activityOK) 856 4 = true := by decide +kernel
private theorem active860 : run (Active5.activityOK) 860 4 = true := by decide +kernel
theorem active : Span (Active5.activityOK) 832 864 := (join (join (join (sound active832) (sound active836)) (join (sound active840) (sound active844))) (join (join (sound active848) (sound active852)) (join (sound active856) (sound active860))))
end TuranK4Minus.ActiveChecks7.B26
