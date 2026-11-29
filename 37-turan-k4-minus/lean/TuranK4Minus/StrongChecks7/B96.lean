import TuranK4Minus.StrongHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.StrongChecks7.B96
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts6144 : run (StrongHost.check) 6144 4 = true := by decide +kernel
private theorem hosts6148 : run (StrongHost.check) 6148 4 = true := by decide +kernel
private theorem hosts6152 : run (StrongHost.check) 6152 4 = true := by decide +kernel
private theorem hosts6156 : run (StrongHost.check) 6156 4 = true := by decide +kernel
private theorem hosts6160 : run (StrongHost.check) 6160 4 = true := by decide +kernel
private theorem hosts6164 : run (StrongHost.check) 6164 4 = true := by decide +kernel
private theorem hosts6168 : run (StrongHost.check) 6168 4 = true := by decide +kernel
private theorem hosts6172 : run (StrongHost.check) 6172 4 = true := by decide +kernel
private theorem hosts6176 : run (StrongHost.check) 6176 4 = true := by decide +kernel
private theorem hosts6180 : run (StrongHost.check) 6180 4 = true := by decide +kernel
private theorem hosts6184 : run (StrongHost.check) 6184 4 = true := by decide +kernel
private theorem hosts6188 : run (StrongHost.check) 6188 4 = true := by decide +kernel
private theorem hosts6192 : run (StrongHost.check) 6192 4 = true := by decide +kernel
private theorem hosts6196 : run (StrongHost.check) 6196 4 = true := by decide +kernel
private theorem hosts6200 : run (StrongHost.check) 6200 4 = true := by decide +kernel
private theorem hosts6204 : run (StrongHost.check) 6204 4 = true := by decide +kernel
theorem hosts : Span (StrongHost.check) 6144 6208 := (join (join (join (join (sound hosts6144) (sound hosts6148)) (join (sound hosts6152) (sound hosts6156))) (join (join (sound hosts6160) (sound hosts6164)) (join (sound hosts6168) (sound hosts6172)))) (join (join (join (sound hosts6176) (sound hosts6180)) (join (sound hosts6184) (sound hosts6188))) (join (join (sound hosts6192) (sound hosts6196)) (join (sound hosts6200) (sound hosts6204)))))
end TuranK4Minus.StrongChecks7.B96
