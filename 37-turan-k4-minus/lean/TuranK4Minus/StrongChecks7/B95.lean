import TuranK4Minus.StrongHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.StrongChecks7.B95
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts6080 : run (StrongHost.check) 6080 4 = true := by decide +kernel
private theorem hosts6084 : run (StrongHost.check) 6084 4 = true := by decide +kernel
private theorem hosts6088 : run (StrongHost.check) 6088 4 = true := by decide +kernel
private theorem hosts6092 : run (StrongHost.check) 6092 4 = true := by decide +kernel
private theorem hosts6096 : run (StrongHost.check) 6096 4 = true := by decide +kernel
private theorem hosts6100 : run (StrongHost.check) 6100 4 = true := by decide +kernel
private theorem hosts6104 : run (StrongHost.check) 6104 4 = true := by decide +kernel
private theorem hosts6108 : run (StrongHost.check) 6108 4 = true := by decide +kernel
private theorem hosts6112 : run (StrongHost.check) 6112 4 = true := by decide +kernel
private theorem hosts6116 : run (StrongHost.check) 6116 4 = true := by decide +kernel
private theorem hosts6120 : run (StrongHost.check) 6120 4 = true := by decide +kernel
private theorem hosts6124 : run (StrongHost.check) 6124 4 = true := by decide +kernel
private theorem hosts6128 : run (StrongHost.check) 6128 4 = true := by decide +kernel
private theorem hosts6132 : run (StrongHost.check) 6132 4 = true := by decide +kernel
private theorem hosts6136 : run (StrongHost.check) 6136 4 = true := by decide +kernel
private theorem hosts6140 : run (StrongHost.check) 6140 4 = true := by decide +kernel
theorem hosts : Span (StrongHost.check) 6080 6144 := (join (join (join (join (sound hosts6080) (sound hosts6084)) (join (sound hosts6088) (sound hosts6092))) (join (join (sound hosts6096) (sound hosts6100)) (join (sound hosts6104) (sound hosts6108)))) (join (join (join (sound hosts6112) (sound hosts6116)) (join (sound hosts6120) (sound hosts6124))) (join (join (sound hosts6128) (sound hosts6132)) (join (sound hosts6136) (sound hosts6140)))))
end TuranK4Minus.StrongChecks7.B95
