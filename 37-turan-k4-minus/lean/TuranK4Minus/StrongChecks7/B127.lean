import TuranK4Minus.StrongHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.StrongChecks7.B127
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts8128 : run (StrongHost.check) 8128 4 = true := by decide +kernel
private theorem hosts8132 : run (StrongHost.check) 8132 4 = true := by decide +kernel
private theorem hosts8136 : run (StrongHost.check) 8136 4 = true := by decide +kernel
private theorem hosts8140 : run (StrongHost.check) 8140 4 = true := by decide +kernel
private theorem hosts8144 : run (StrongHost.check) 8144 4 = true := by decide +kernel
private theorem hosts8148 : run (StrongHost.check) 8148 4 = true := by decide +kernel
private theorem hosts8152 : run (StrongHost.check) 8152 4 = true := by decide +kernel
private theorem hosts8156 : run (StrongHost.check) 8156 1 = true := by decide +kernel
theorem hosts : Span (StrongHost.check) 8128 8157 := (join (join (join (sound hosts8128) (sound hosts8132)) (join (sound hosts8136) (sound hosts8140))) (join (join (sound hosts8144) (sound hosts8148)) (join (sound hosts8152) (sound hosts8156))))
end TuranK4Minus.StrongChecks7.B127
