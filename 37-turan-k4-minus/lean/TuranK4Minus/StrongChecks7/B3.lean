import TuranK4Minus.StrongHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.StrongChecks7.B3
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts192 : run (StrongHost.check) 192 4 = true := by decide +kernel
private theorem hosts196 : run (StrongHost.check) 196 4 = true := by decide +kernel
private theorem hosts200 : run (StrongHost.check) 200 4 = true := by decide +kernel
private theorem hosts204 : run (StrongHost.check) 204 4 = true := by decide +kernel
private theorem hosts208 : run (StrongHost.check) 208 4 = true := by decide +kernel
private theorem hosts212 : run (StrongHost.check) 212 4 = true := by decide +kernel
private theorem hosts216 : run (StrongHost.check) 216 4 = true := by decide +kernel
private theorem hosts220 : run (StrongHost.check) 220 4 = true := by decide +kernel
private theorem hosts224 : run (StrongHost.check) 224 4 = true := by decide +kernel
private theorem hosts228 : run (StrongHost.check) 228 4 = true := by decide +kernel
private theorem hosts232 : run (StrongHost.check) 232 4 = true := by decide +kernel
private theorem hosts236 : run (StrongHost.check) 236 4 = true := by decide +kernel
private theorem hosts240 : run (StrongHost.check) 240 4 = true := by decide +kernel
private theorem hosts244 : run (StrongHost.check) 244 4 = true := by decide +kernel
private theorem hosts248 : run (StrongHost.check) 248 4 = true := by decide +kernel
private theorem hosts252 : run (StrongHost.check) 252 4 = true := by decide +kernel
theorem hosts : Span (StrongHost.check) 192 256 := (join (join (join (join (sound hosts192) (sound hosts196)) (join (sound hosts200) (sound hosts204))) (join (join (sound hosts208) (sound hosts212)) (join (sound hosts216) (sound hosts220)))) (join (join (join (sound hosts224) (sound hosts228)) (join (sound hosts232) (sound hosts236))) (join (join (sound hosts240) (sound hosts244)) (join (sound hosts248) (sound hosts252)))))
end TuranK4Minus.StrongChecks7.B3
