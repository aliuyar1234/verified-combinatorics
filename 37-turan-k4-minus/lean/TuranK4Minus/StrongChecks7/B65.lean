import TuranK4Minus.StrongHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.StrongChecks7.B65
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts4160 : run (StrongHost.check) 4160 4 = true := by decide +kernel
private theorem hosts4164 : run (StrongHost.check) 4164 4 = true := by decide +kernel
private theorem hosts4168 : run (StrongHost.check) 4168 4 = true := by decide +kernel
private theorem hosts4172 : run (StrongHost.check) 4172 4 = true := by decide +kernel
private theorem hosts4176 : run (StrongHost.check) 4176 4 = true := by decide +kernel
private theorem hosts4180 : run (StrongHost.check) 4180 4 = true := by decide +kernel
private theorem hosts4184 : run (StrongHost.check) 4184 4 = true := by decide +kernel
private theorem hosts4188 : run (StrongHost.check) 4188 4 = true := by decide +kernel
private theorem hosts4192 : run (StrongHost.check) 4192 4 = true := by decide +kernel
private theorem hosts4196 : run (StrongHost.check) 4196 4 = true := by decide +kernel
private theorem hosts4200 : run (StrongHost.check) 4200 4 = true := by decide +kernel
private theorem hosts4204 : run (StrongHost.check) 4204 4 = true := by decide +kernel
private theorem hosts4208 : run (StrongHost.check) 4208 4 = true := by decide +kernel
private theorem hosts4212 : run (StrongHost.check) 4212 4 = true := by decide +kernel
private theorem hosts4216 : run (StrongHost.check) 4216 4 = true := by decide +kernel
private theorem hosts4220 : run (StrongHost.check) 4220 4 = true := by decide +kernel
theorem hosts : Span (StrongHost.check) 4160 4224 := (join (join (join (join (sound hosts4160) (sound hosts4164)) (join (sound hosts4168) (sound hosts4172))) (join (join (sound hosts4176) (sound hosts4180)) (join (sound hosts4184) (sound hosts4188)))) (join (join (join (sound hosts4192) (sound hosts4196)) (join (sound hosts4200) (sound hosts4204))) (join (join (sound hosts4208) (sound hosts4212)) (join (sound hosts4216) (sound hosts4220)))))
end TuranK4Minus.StrongChecks7.B65
