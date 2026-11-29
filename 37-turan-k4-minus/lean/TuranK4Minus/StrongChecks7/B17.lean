import TuranK4Minus.StrongHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.StrongChecks7.B17
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts1088 : run (StrongHost.check) 1088 4 = true := by decide +kernel
private theorem hosts1092 : run (StrongHost.check) 1092 4 = true := by decide +kernel
private theorem hosts1096 : run (StrongHost.check) 1096 4 = true := by decide +kernel
private theorem hosts1100 : run (StrongHost.check) 1100 4 = true := by decide +kernel
private theorem hosts1104 : run (StrongHost.check) 1104 4 = true := by decide +kernel
private theorem hosts1108 : run (StrongHost.check) 1108 4 = true := by decide +kernel
private theorem hosts1112 : run (StrongHost.check) 1112 4 = true := by decide +kernel
private theorem hosts1116 : run (StrongHost.check) 1116 4 = true := by decide +kernel
private theorem hosts1120 : run (StrongHost.check) 1120 4 = true := by decide +kernel
private theorem hosts1124 : run (StrongHost.check) 1124 4 = true := by decide +kernel
private theorem hosts1128 : run (StrongHost.check) 1128 4 = true := by decide +kernel
private theorem hosts1132 : run (StrongHost.check) 1132 4 = true := by decide +kernel
private theorem hosts1136 : run (StrongHost.check) 1136 4 = true := by decide +kernel
private theorem hosts1140 : run (StrongHost.check) 1140 4 = true := by decide +kernel
private theorem hosts1144 : run (StrongHost.check) 1144 4 = true := by decide +kernel
private theorem hosts1148 : run (StrongHost.check) 1148 4 = true := by decide +kernel
theorem hosts : Span (StrongHost.check) 1088 1152 := (join (join (join (join (sound hosts1088) (sound hosts1092)) (join (sound hosts1096) (sound hosts1100))) (join (join (sound hosts1104) (sound hosts1108)) (join (sound hosts1112) (sound hosts1116)))) (join (join (join (sound hosts1120) (sound hosts1124)) (join (sound hosts1128) (sound hosts1132))) (join (join (sound hosts1136) (sound hosts1140)) (join (sound hosts1144) (sound hosts1148)))))
end TuranK4Minus.StrongChecks7.B17
