import TuranK4Minus.StrongHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.StrongChecks7.B18
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts1152 : run (StrongHost.check) 1152 4 = true := by decide +kernel
private theorem hosts1156 : run (StrongHost.check) 1156 4 = true := by decide +kernel
private theorem hosts1160 : run (StrongHost.check) 1160 4 = true := by decide +kernel
private theorem hosts1164 : run (StrongHost.check) 1164 4 = true := by decide +kernel
private theorem hosts1168 : run (StrongHost.check) 1168 4 = true := by decide +kernel
private theorem hosts1172 : run (StrongHost.check) 1172 4 = true := by decide +kernel
private theorem hosts1176 : run (StrongHost.check) 1176 4 = true := by decide +kernel
private theorem hosts1180 : run (StrongHost.check) 1180 4 = true := by decide +kernel
private theorem hosts1184 : run (StrongHost.check) 1184 4 = true := by decide +kernel
private theorem hosts1188 : run (StrongHost.check) 1188 4 = true := by decide +kernel
private theorem hosts1192 : run (StrongHost.check) 1192 4 = true := by decide +kernel
private theorem hosts1196 : run (StrongHost.check) 1196 4 = true := by decide +kernel
private theorem hosts1200 : run (StrongHost.check) 1200 4 = true := by decide +kernel
private theorem hosts1204 : run (StrongHost.check) 1204 4 = true := by decide +kernel
private theorem hosts1208 : run (StrongHost.check) 1208 4 = true := by decide +kernel
private theorem hosts1212 : run (StrongHost.check) 1212 4 = true := by decide +kernel
theorem hosts : Span (StrongHost.check) 1152 1216 := (join (join (join (join (sound hosts1152) (sound hosts1156)) (join (sound hosts1160) (sound hosts1164))) (join (join (sound hosts1168) (sound hosts1172)) (join (sound hosts1176) (sound hosts1180)))) (join (join (join (sound hosts1184) (sound hosts1188)) (join (sound hosts1192) (sound hosts1196))) (join (join (sound hosts1200) (sound hosts1204)) (join (sound hosts1208) (sound hosts1212)))))
end TuranK4Minus.StrongChecks7.B18
