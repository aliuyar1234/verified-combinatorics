import TuranK4Minus.StrongHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.StrongChecks7.B81
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts5184 : run (StrongHost.check) 5184 4 = true := by decide +kernel
private theorem hosts5188 : run (StrongHost.check) 5188 4 = true := by decide +kernel
private theorem hosts5192 : run (StrongHost.check) 5192 4 = true := by decide +kernel
private theorem hosts5196 : run (StrongHost.check) 5196 4 = true := by decide +kernel
private theorem hosts5200 : run (StrongHost.check) 5200 4 = true := by decide +kernel
private theorem hosts5204 : run (StrongHost.check) 5204 4 = true := by decide +kernel
private theorem hosts5208 : run (StrongHost.check) 5208 4 = true := by decide +kernel
private theorem hosts5212 : run (StrongHost.check) 5212 4 = true := by decide +kernel
private theorem hosts5216 : run (StrongHost.check) 5216 4 = true := by decide +kernel
private theorem hosts5220 : run (StrongHost.check) 5220 4 = true := by decide +kernel
private theorem hosts5224 : run (StrongHost.check) 5224 4 = true := by decide +kernel
private theorem hosts5228 : run (StrongHost.check) 5228 4 = true := by decide +kernel
private theorem hosts5232 : run (StrongHost.check) 5232 4 = true := by decide +kernel
private theorem hosts5236 : run (StrongHost.check) 5236 4 = true := by decide +kernel
private theorem hosts5240 : run (StrongHost.check) 5240 4 = true := by decide +kernel
private theorem hosts5244 : run (StrongHost.check) 5244 4 = true := by decide +kernel
theorem hosts : Span (StrongHost.check) 5184 5248 := (join (join (join (join (sound hosts5184) (sound hosts5188)) (join (sound hosts5192) (sound hosts5196))) (join (join (sound hosts5200) (sound hosts5204)) (join (sound hosts5208) (sound hosts5212)))) (join (join (join (sound hosts5216) (sound hosts5220)) (join (sound hosts5224) (sound hosts5228))) (join (join (sound hosts5232) (sound hosts5236)) (join (sound hosts5240) (sound hosts5244)))))
end TuranK4Minus.StrongChecks7.B81
