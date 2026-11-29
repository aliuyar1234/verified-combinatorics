import TuranK4Minus.StrongHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.StrongChecks7.B19
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts1216 : run (StrongHost.check) 1216 4 = true := by decide +kernel
private theorem hosts1220 : run (StrongHost.check) 1220 4 = true := by decide +kernel
private theorem hosts1224 : run (StrongHost.check) 1224 4 = true := by decide +kernel
private theorem hosts1228 : run (StrongHost.check) 1228 4 = true := by decide +kernel
private theorem hosts1232 : run (StrongHost.check) 1232 4 = true := by decide +kernel
private theorem hosts1236 : run (StrongHost.check) 1236 4 = true := by decide +kernel
private theorem hosts1240 : run (StrongHost.check) 1240 4 = true := by decide +kernel
private theorem hosts1244 : run (StrongHost.check) 1244 4 = true := by decide +kernel
private theorem hosts1248 : run (StrongHost.check) 1248 4 = true := by decide +kernel
private theorem hosts1252 : run (StrongHost.check) 1252 4 = true := by decide +kernel
private theorem hosts1256 : run (StrongHost.check) 1256 4 = true := by decide +kernel
private theorem hosts1260 : run (StrongHost.check) 1260 4 = true := by decide +kernel
private theorem hosts1264 : run (StrongHost.check) 1264 4 = true := by decide +kernel
private theorem hosts1268 : run (StrongHost.check) 1268 4 = true := by decide +kernel
private theorem hosts1272 : run (StrongHost.check) 1272 4 = true := by decide +kernel
private theorem hosts1276 : run (StrongHost.check) 1276 4 = true := by decide +kernel
theorem hosts : Span (StrongHost.check) 1216 1280 := (join (join (join (join (sound hosts1216) (sound hosts1220)) (join (sound hosts1224) (sound hosts1228))) (join (join (sound hosts1232) (sound hosts1236)) (join (sound hosts1240) (sound hosts1244)))) (join (join (join (sound hosts1248) (sound hosts1252)) (join (sound hosts1256) (sound hosts1260))) (join (join (sound hosts1264) (sound hosts1268)) (join (sound hosts1272) (sound hosts1276)))))
end TuranK4Minus.StrongChecks7.B19
