import TuranK4Minus.Active5
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ActiveChecks7.B28
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem active896 : run (Active5.activityOK) 896 4 = true := by decide +kernel
private theorem active900 : run (Active5.activityOK) 900 4 = true := by decide +kernel
private theorem active904 : run (Active5.activityOK) 904 4 = true := by decide +kernel
private theorem active908 : run (Active5.activityOK) 908 4 = true := by decide +kernel
private theorem active912 : run (Active5.activityOK) 912 4 = true := by decide +kernel
private theorem active916 : run (Active5.activityOK) 916 4 = true := by decide +kernel
private theorem active920 : run (Active5.activityOK) 920 4 = true := by decide +kernel
private theorem active924 : run (Active5.activityOK) 924 4 = true := by decide +kernel
theorem active : Span (Active5.activityOK) 896 928 := (join (join (join (sound active896) (sound active900)) (join (sound active904) (sound active908))) (join (join (sound active912) (sound active916)) (join (sound active920) (sound active924))))
end TuranK4Minus.ActiveChecks7.B28
