import TuranK4Minus.StrongHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.StrongChecks7.B116
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts7424 : run (StrongHost.check) 7424 4 = true := by decide +kernel
private theorem hosts7428 : run (StrongHost.check) 7428 4 = true := by decide +kernel
private theorem hosts7432 : run (StrongHost.check) 7432 4 = true := by decide +kernel
private theorem hosts7436 : run (StrongHost.check) 7436 4 = true := by decide +kernel
private theorem hosts7440 : run (StrongHost.check) 7440 4 = true := by decide +kernel
private theorem hosts7444 : run (StrongHost.check) 7444 4 = true := by decide +kernel
private theorem hosts7448 : run (StrongHost.check) 7448 4 = true := by decide +kernel
private theorem hosts7452 : run (StrongHost.check) 7452 4 = true := by decide +kernel
private theorem hosts7456 : run (StrongHost.check) 7456 4 = true := by decide +kernel
private theorem hosts7460 : run (StrongHost.check) 7460 4 = true := by decide +kernel
private theorem hosts7464 : run (StrongHost.check) 7464 4 = true := by decide +kernel
private theorem hosts7468 : run (StrongHost.check) 7468 4 = true := by decide +kernel
private theorem hosts7472 : run (StrongHost.check) 7472 4 = true := by decide +kernel
private theorem hosts7476 : run (StrongHost.check) 7476 4 = true := by decide +kernel
private theorem hosts7480 : run (StrongHost.check) 7480 4 = true := by decide +kernel
private theorem hosts7484 : run (StrongHost.check) 7484 4 = true := by decide +kernel
theorem hosts : Span (StrongHost.check) 7424 7488 := (join (join (join (join (sound hosts7424) (sound hosts7428)) (join (sound hosts7432) (sound hosts7436))) (join (join (sound hosts7440) (sound hosts7444)) (join (sound hosts7448) (sound hosts7452)))) (join (join (join (sound hosts7456) (sound hosts7460)) (join (sound hosts7464) (sound hosts7468))) (join (join (sound hosts7472) (sound hosts7476)) (join (sound hosts7480) (sound hosts7484)))))
end TuranK4Minus.StrongChecks7.B116
