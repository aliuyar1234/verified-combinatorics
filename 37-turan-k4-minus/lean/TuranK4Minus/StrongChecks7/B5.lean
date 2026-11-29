import TuranK4Minus.StrongHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.StrongChecks7.B5
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts320 : run (StrongHost.check) 320 4 = true := by decide +kernel
private theorem hosts324 : run (StrongHost.check) 324 4 = true := by decide +kernel
private theorem hosts328 : run (StrongHost.check) 328 4 = true := by decide +kernel
private theorem hosts332 : run (StrongHost.check) 332 4 = true := by decide +kernel
private theorem hosts336 : run (StrongHost.check) 336 4 = true := by decide +kernel
private theorem hosts340 : run (StrongHost.check) 340 4 = true := by decide +kernel
private theorem hosts344 : run (StrongHost.check) 344 4 = true := by decide +kernel
private theorem hosts348 : run (StrongHost.check) 348 4 = true := by decide +kernel
private theorem hosts352 : run (StrongHost.check) 352 4 = true := by decide +kernel
private theorem hosts356 : run (StrongHost.check) 356 4 = true := by decide +kernel
private theorem hosts360 : run (StrongHost.check) 360 4 = true := by decide +kernel
private theorem hosts364 : run (StrongHost.check) 364 4 = true := by decide +kernel
private theorem hosts368 : run (StrongHost.check) 368 4 = true := by decide +kernel
private theorem hosts372 : run (StrongHost.check) 372 4 = true := by decide +kernel
private theorem hosts376 : run (StrongHost.check) 376 4 = true := by decide +kernel
private theorem hosts380 : run (StrongHost.check) 380 4 = true := by decide +kernel
theorem hosts : Span (StrongHost.check) 320 384 := (join (join (join (join (sound hosts320) (sound hosts324)) (join (sound hosts328) (sound hosts332))) (join (join (sound hosts336) (sound hosts340)) (join (sound hosts344) (sound hosts348)))) (join (join (join (sound hosts352) (sound hosts356)) (join (sound hosts360) (sound hosts364))) (join (join (sound hosts368) (sound hosts372)) (join (sound hosts376) (sound hosts380)))))
end TuranK4Minus.StrongChecks7.B5
