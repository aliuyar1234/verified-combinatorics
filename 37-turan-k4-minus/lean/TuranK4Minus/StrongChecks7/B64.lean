import TuranK4Minus.StrongHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.StrongChecks7.B64
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts4096 : run (StrongHost.check) 4096 4 = true := by decide +kernel
private theorem hosts4100 : run (StrongHost.check) 4100 4 = true := by decide +kernel
private theorem hosts4104 : run (StrongHost.check) 4104 4 = true := by decide +kernel
private theorem hosts4108 : run (StrongHost.check) 4108 4 = true := by decide +kernel
private theorem hosts4112 : run (StrongHost.check) 4112 4 = true := by decide +kernel
private theorem hosts4116 : run (StrongHost.check) 4116 4 = true := by decide +kernel
private theorem hosts4120 : run (StrongHost.check) 4120 4 = true := by decide +kernel
private theorem hosts4124 : run (StrongHost.check) 4124 4 = true := by decide +kernel
private theorem hosts4128 : run (StrongHost.check) 4128 4 = true := by decide +kernel
private theorem hosts4132 : run (StrongHost.check) 4132 4 = true := by decide +kernel
private theorem hosts4136 : run (StrongHost.check) 4136 4 = true := by decide +kernel
private theorem hosts4140 : run (StrongHost.check) 4140 4 = true := by decide +kernel
private theorem hosts4144 : run (StrongHost.check) 4144 4 = true := by decide +kernel
private theorem hosts4148 : run (StrongHost.check) 4148 4 = true := by decide +kernel
private theorem hosts4152 : run (StrongHost.check) 4152 4 = true := by decide +kernel
private theorem hosts4156 : run (StrongHost.check) 4156 4 = true := by decide +kernel
theorem hosts : Span (StrongHost.check) 4096 4160 := (join (join (join (join (sound hosts4096) (sound hosts4100)) (join (sound hosts4104) (sound hosts4108))) (join (join (sound hosts4112) (sound hosts4116)) (join (sound hosts4120) (sound hosts4124)))) (join (join (join (sound hosts4128) (sound hosts4132)) (join (sound hosts4136) (sound hosts4140))) (join (join (sound hosts4144) (sound hosts4148)) (join (sound hosts4152) (sound hosts4156)))))
end TuranK4Minus.StrongChecks7.B64
