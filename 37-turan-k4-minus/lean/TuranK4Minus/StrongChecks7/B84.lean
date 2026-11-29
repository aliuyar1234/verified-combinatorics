import TuranK4Minus.StrongHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.StrongChecks7.B84
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts5376 : run (StrongHost.check) 5376 4 = true := by decide +kernel
private theorem hosts5380 : run (StrongHost.check) 5380 4 = true := by decide +kernel
private theorem hosts5384 : run (StrongHost.check) 5384 4 = true := by decide +kernel
private theorem hosts5388 : run (StrongHost.check) 5388 4 = true := by decide +kernel
private theorem hosts5392 : run (StrongHost.check) 5392 4 = true := by decide +kernel
private theorem hosts5396 : run (StrongHost.check) 5396 4 = true := by decide +kernel
private theorem hosts5400 : run (StrongHost.check) 5400 4 = true := by decide +kernel
private theorem hosts5404 : run (StrongHost.check) 5404 4 = true := by decide +kernel
private theorem hosts5408 : run (StrongHost.check) 5408 4 = true := by decide +kernel
private theorem hosts5412 : run (StrongHost.check) 5412 4 = true := by decide +kernel
private theorem hosts5416 : run (StrongHost.check) 5416 4 = true := by decide +kernel
private theorem hosts5420 : run (StrongHost.check) 5420 4 = true := by decide +kernel
private theorem hosts5424 : run (StrongHost.check) 5424 4 = true := by decide +kernel
private theorem hosts5428 : run (StrongHost.check) 5428 4 = true := by decide +kernel
private theorem hosts5432 : run (StrongHost.check) 5432 4 = true := by decide +kernel
private theorem hosts5436 : run (StrongHost.check) 5436 4 = true := by decide +kernel
theorem hosts : Span (StrongHost.check) 5376 5440 := (join (join (join (join (sound hosts5376) (sound hosts5380)) (join (sound hosts5384) (sound hosts5388))) (join (join (sound hosts5392) (sound hosts5396)) (join (sound hosts5400) (sound hosts5404)))) (join (join (join (sound hosts5408) (sound hosts5412)) (join (sound hosts5416) (sound hosts5420))) (join (join (sound hosts5424) (sound hosts5428)) (join (sound hosts5432) (sound hosts5436)))))
end TuranK4Minus.StrongChecks7.B84
