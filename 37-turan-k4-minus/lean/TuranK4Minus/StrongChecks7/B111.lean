import TuranK4Minus.StrongHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.StrongChecks7.B111
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts7104 : run (StrongHost.check) 7104 4 = true := by decide +kernel
private theorem hosts7108 : run (StrongHost.check) 7108 4 = true := by decide +kernel
private theorem hosts7112 : run (StrongHost.check) 7112 4 = true := by decide +kernel
private theorem hosts7116 : run (StrongHost.check) 7116 4 = true := by decide +kernel
private theorem hosts7120 : run (StrongHost.check) 7120 4 = true := by decide +kernel
private theorem hosts7124 : run (StrongHost.check) 7124 4 = true := by decide +kernel
private theorem hosts7128 : run (StrongHost.check) 7128 4 = true := by decide +kernel
private theorem hosts7132 : run (StrongHost.check) 7132 4 = true := by decide +kernel
private theorem hosts7136 : run (StrongHost.check) 7136 4 = true := by decide +kernel
private theorem hosts7140 : run (StrongHost.check) 7140 4 = true := by decide +kernel
private theorem hosts7144 : run (StrongHost.check) 7144 4 = true := by decide +kernel
private theorem hosts7148 : run (StrongHost.check) 7148 4 = true := by decide +kernel
private theorem hosts7152 : run (StrongHost.check) 7152 4 = true := by decide +kernel
private theorem hosts7156 : run (StrongHost.check) 7156 4 = true := by decide +kernel
private theorem hosts7160 : run (StrongHost.check) 7160 4 = true := by decide +kernel
private theorem hosts7164 : run (StrongHost.check) 7164 4 = true := by decide +kernel
theorem hosts : Span (StrongHost.check) 7104 7168 := (join (join (join (join (sound hosts7104) (sound hosts7108)) (join (sound hosts7112) (sound hosts7116))) (join (join (sound hosts7120) (sound hosts7124)) (join (sound hosts7128) (sound hosts7132)))) (join (join (join (sound hosts7136) (sound hosts7140)) (join (sound hosts7144) (sound hosts7148))) (join (join (sound hosts7152) (sound hosts7156)) (join (sound hosts7160) (sound hosts7164)))))
end TuranK4Minus.StrongChecks7.B111
