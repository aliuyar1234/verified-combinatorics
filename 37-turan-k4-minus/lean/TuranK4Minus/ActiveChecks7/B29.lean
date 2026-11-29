import TuranK4Minus.Active5
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ActiveChecks7.B29
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem active928 : run (Active5.activityOK) 928 4 = true := by decide +kernel
private theorem active932 : run (Active5.activityOK) 932 4 = true := by decide +kernel
private theorem active936 : run (Active5.activityOK) 936 4 = true := by decide +kernel
private theorem active940 : run (Active5.activityOK) 940 4 = true := by decide +kernel
private theorem active944 : run (Active5.activityOK) 944 4 = true := by decide +kernel
private theorem active948 : run (Active5.activityOK) 948 4 = true := by decide +kernel
private theorem active952 : run (Active5.activityOK) 952 4 = true := by decide +kernel
private theorem active956 : run (Active5.activityOK) 956 4 = true := by decide +kernel
theorem active : Span (Active5.activityOK) 928 960 := (join (join (join (sound active928) (sound active932)) (join (sound active936) (sound active940))) (join (join (sound active944) (sound active948)) (join (sound active952) (sound active956))))
end TuranK4Minus.ActiveChecks7.B29
