import TuranK4Minus.StrongHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.StrongChecks7.B112
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts7168 : run (StrongHost.check) 7168 4 = true := by decide +kernel
private theorem hosts7172 : run (StrongHost.check) 7172 4 = true := by decide +kernel
private theorem hosts7176 : run (StrongHost.check) 7176 4 = true := by decide +kernel
private theorem hosts7180 : run (StrongHost.check) 7180 4 = true := by decide +kernel
private theorem hosts7184 : run (StrongHost.check) 7184 4 = true := by decide +kernel
private theorem hosts7188 : run (StrongHost.check) 7188 4 = true := by decide +kernel
private theorem hosts7192 : run (StrongHost.check) 7192 4 = true := by decide +kernel
private theorem hosts7196 : run (StrongHost.check) 7196 4 = true := by decide +kernel
private theorem hosts7200 : run (StrongHost.check) 7200 4 = true := by decide +kernel
private theorem hosts7204 : run (StrongHost.check) 7204 4 = true := by decide +kernel
private theorem hosts7208 : run (StrongHost.check) 7208 4 = true := by decide +kernel
private theorem hosts7212 : run (StrongHost.check) 7212 4 = true := by decide +kernel
private theorem hosts7216 : run (StrongHost.check) 7216 4 = true := by decide +kernel
private theorem hosts7220 : run (StrongHost.check) 7220 4 = true := by decide +kernel
private theorem hosts7224 : run (StrongHost.check) 7224 4 = true := by decide +kernel
private theorem hosts7228 : run (StrongHost.check) 7228 4 = true := by decide +kernel
theorem hosts : Span (StrongHost.check) 7168 7232 := (join (join (join (join (sound hosts7168) (sound hosts7172)) (join (sound hosts7176) (sound hosts7180))) (join (join (sound hosts7184) (sound hosts7188)) (join (sound hosts7192) (sound hosts7196)))) (join (join (join (sound hosts7200) (sound hosts7204)) (join (sound hosts7208) (sound hosts7212))) (join (join (sound hosts7216) (sound hosts7220)) (join (sound hosts7224) (sound hosts7228)))))
end TuranK4Minus.StrongChecks7.B112
