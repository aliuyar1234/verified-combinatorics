import TuranK4Minus.StrongHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.StrongChecks7.B20
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts1280 : run (StrongHost.check) 1280 4 = true := by decide +kernel
private theorem hosts1284 : run (StrongHost.check) 1284 4 = true := by decide +kernel
private theorem hosts1288 : run (StrongHost.check) 1288 4 = true := by decide +kernel
private theorem hosts1292 : run (StrongHost.check) 1292 4 = true := by decide +kernel
private theorem hosts1296 : run (StrongHost.check) 1296 4 = true := by decide +kernel
private theorem hosts1300 : run (StrongHost.check) 1300 4 = true := by decide +kernel
private theorem hosts1304 : run (StrongHost.check) 1304 4 = true := by decide +kernel
private theorem hosts1308 : run (StrongHost.check) 1308 4 = true := by decide +kernel
private theorem hosts1312 : run (StrongHost.check) 1312 4 = true := by decide +kernel
private theorem hosts1316 : run (StrongHost.check) 1316 4 = true := by decide +kernel
private theorem hosts1320 : run (StrongHost.check) 1320 4 = true := by decide +kernel
private theorem hosts1324 : run (StrongHost.check) 1324 4 = true := by decide +kernel
private theorem hosts1328 : run (StrongHost.check) 1328 4 = true := by decide +kernel
private theorem hosts1332 : run (StrongHost.check) 1332 4 = true := by decide +kernel
private theorem hosts1336 : run (StrongHost.check) 1336 4 = true := by decide +kernel
private theorem hosts1340 : run (StrongHost.check) 1340 4 = true := by decide +kernel
theorem hosts : Span (StrongHost.check) 1280 1344 := (join (join (join (join (sound hosts1280) (sound hosts1284)) (join (sound hosts1288) (sound hosts1292))) (join (join (sound hosts1296) (sound hosts1300)) (join (sound hosts1304) (sound hosts1308)))) (join (join (join (sound hosts1312) (sound hosts1316)) (join (sound hosts1320) (sound hosts1324))) (join (join (sound hosts1328) (sound hosts1332)) (join (sound hosts1336) (sound hosts1340)))))
end TuranK4Minus.StrongChecks7.B20
