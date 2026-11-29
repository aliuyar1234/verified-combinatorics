import TuranK4Minus.StrongHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.StrongChecks7.B79
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts5056 : run (StrongHost.check) 5056 4 = true := by decide +kernel
private theorem hosts5060 : run (StrongHost.check) 5060 4 = true := by decide +kernel
private theorem hosts5064 : run (StrongHost.check) 5064 4 = true := by decide +kernel
private theorem hosts5068 : run (StrongHost.check) 5068 4 = true := by decide +kernel
private theorem hosts5072 : run (StrongHost.check) 5072 4 = true := by decide +kernel
private theorem hosts5076 : run (StrongHost.check) 5076 4 = true := by decide +kernel
private theorem hosts5080 : run (StrongHost.check) 5080 4 = true := by decide +kernel
private theorem hosts5084 : run (StrongHost.check) 5084 4 = true := by decide +kernel
private theorem hosts5088 : run (StrongHost.check) 5088 4 = true := by decide +kernel
private theorem hosts5092 : run (StrongHost.check) 5092 4 = true := by decide +kernel
private theorem hosts5096 : run (StrongHost.check) 5096 4 = true := by decide +kernel
private theorem hosts5100 : run (StrongHost.check) 5100 4 = true := by decide +kernel
private theorem hosts5104 : run (StrongHost.check) 5104 4 = true := by decide +kernel
private theorem hosts5108 : run (StrongHost.check) 5108 4 = true := by decide +kernel
private theorem hosts5112 : run (StrongHost.check) 5112 4 = true := by decide +kernel
private theorem hosts5116 : run (StrongHost.check) 5116 4 = true := by decide +kernel
theorem hosts : Span (StrongHost.check) 5056 5120 := (join (join (join (join (sound hosts5056) (sound hosts5060)) (join (sound hosts5064) (sound hosts5068))) (join (join (sound hosts5072) (sound hosts5076)) (join (sound hosts5080) (sound hosts5084)))) (join (join (join (sound hosts5088) (sound hosts5092)) (join (sound hosts5096) (sound hosts5100))) (join (join (sound hosts5104) (sound hosts5108)) (join (sound hosts5112) (sound hosts5116)))))
end TuranK4Minus.StrongChecks7.B79
