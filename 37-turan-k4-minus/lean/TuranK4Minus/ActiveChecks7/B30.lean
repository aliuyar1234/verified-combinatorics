import TuranK4Minus.Active5
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ActiveChecks7.B30
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem active960 : run (Active5.activityOK) 960 4 = true := by decide +kernel
private theorem active964 : run (Active5.activityOK) 964 4 = true := by decide +kernel
private theorem active968 : run (Active5.activityOK) 968 4 = true := by decide +kernel
private theorem active972 : run (Active5.activityOK) 972 4 = true := by decide +kernel
private theorem active976 : run (Active5.activityOK) 976 4 = true := by decide +kernel
private theorem active980 : run (Active5.activityOK) 980 4 = true := by decide +kernel
private theorem active984 : run (Active5.activityOK) 984 4 = true := by decide +kernel
private theorem active988 : run (Active5.activityOK) 988 4 = true := by decide +kernel
theorem active : Span (Active5.activityOK) 960 992 := (join (join (join (sound active960) (sound active964)) (join (sound active968) (sound active972))) (join (join (sound active976) (sound active980)) (join (sound active984) (sound active988))))
end TuranK4Minus.ActiveChecks7.B30
