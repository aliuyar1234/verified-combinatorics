import TuranK4Minus.StrongHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.StrongChecks7.B2
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts128 : run (StrongHost.check) 128 4 = true := by decide +kernel
private theorem hosts132 : run (StrongHost.check) 132 4 = true := by decide +kernel
private theorem hosts136 : run (StrongHost.check) 136 4 = true := by decide +kernel
private theorem hosts140 : run (StrongHost.check) 140 4 = true := by decide +kernel
private theorem hosts144 : run (StrongHost.check) 144 4 = true := by decide +kernel
private theorem hosts148 : run (StrongHost.check) 148 4 = true := by decide +kernel
private theorem hosts152 : run (StrongHost.check) 152 4 = true := by decide +kernel
private theorem hosts156 : run (StrongHost.check) 156 4 = true := by decide +kernel
private theorem hosts160 : run (StrongHost.check) 160 4 = true := by decide +kernel
private theorem hosts164 : run (StrongHost.check) 164 4 = true := by decide +kernel
private theorem hosts168 : run (StrongHost.check) 168 4 = true := by decide +kernel
private theorem hosts172 : run (StrongHost.check) 172 4 = true := by decide +kernel
private theorem hosts176 : run (StrongHost.check) 176 4 = true := by decide +kernel
private theorem hosts180 : run (StrongHost.check) 180 4 = true := by decide +kernel
private theorem hosts184 : run (StrongHost.check) 184 4 = true := by decide +kernel
private theorem hosts188 : run (StrongHost.check) 188 4 = true := by decide +kernel
theorem hosts : Span (StrongHost.check) 128 192 := (join (join (join (join (sound hosts128) (sound hosts132)) (join (sound hosts136) (sound hosts140))) (join (join (sound hosts144) (sound hosts148)) (join (sound hosts152) (sound hosts156)))) (join (join (join (sound hosts160) (sound hosts164)) (join (sound hosts168) (sound hosts172))) (join (join (sound hosts176) (sound hosts180)) (join (sound hosts184) (sound hosts188)))))
end TuranK4Minus.StrongChecks7.B2
