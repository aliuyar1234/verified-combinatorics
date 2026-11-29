import TuranK4Minus.StrongHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.StrongChecks7.B34
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts2176 : run (StrongHost.check) 2176 4 = true := by decide +kernel
private theorem hosts2180 : run (StrongHost.check) 2180 4 = true := by decide +kernel
private theorem hosts2184 : run (StrongHost.check) 2184 4 = true := by decide +kernel
private theorem hosts2188 : run (StrongHost.check) 2188 4 = true := by decide +kernel
private theorem hosts2192 : run (StrongHost.check) 2192 4 = true := by decide +kernel
private theorem hosts2196 : run (StrongHost.check) 2196 4 = true := by decide +kernel
private theorem hosts2200 : run (StrongHost.check) 2200 4 = true := by decide +kernel
private theorem hosts2204 : run (StrongHost.check) 2204 4 = true := by decide +kernel
private theorem hosts2208 : run (StrongHost.check) 2208 4 = true := by decide +kernel
private theorem hosts2212 : run (StrongHost.check) 2212 4 = true := by decide +kernel
private theorem hosts2216 : run (StrongHost.check) 2216 4 = true := by decide +kernel
private theorem hosts2220 : run (StrongHost.check) 2220 4 = true := by decide +kernel
private theorem hosts2224 : run (StrongHost.check) 2224 4 = true := by decide +kernel
private theorem hosts2228 : run (StrongHost.check) 2228 4 = true := by decide +kernel
private theorem hosts2232 : run (StrongHost.check) 2232 4 = true := by decide +kernel
private theorem hosts2236 : run (StrongHost.check) 2236 4 = true := by decide +kernel
theorem hosts : Span (StrongHost.check) 2176 2240 := (join (join (join (join (sound hosts2176) (sound hosts2180)) (join (sound hosts2184) (sound hosts2188))) (join (join (sound hosts2192) (sound hosts2196)) (join (sound hosts2200) (sound hosts2204)))) (join (join (join (sound hosts2208) (sound hosts2212)) (join (sound hosts2216) (sound hosts2220))) (join (join (sound hosts2224) (sound hosts2228)) (join (sound hosts2232) (sound hosts2236)))))
end TuranK4Minus.StrongChecks7.B34
