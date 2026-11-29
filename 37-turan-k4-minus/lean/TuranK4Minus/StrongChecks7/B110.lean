import TuranK4Minus.StrongHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.StrongChecks7.B110
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts7040 : run (StrongHost.check) 7040 4 = true := by decide +kernel
private theorem hosts7044 : run (StrongHost.check) 7044 4 = true := by decide +kernel
private theorem hosts7048 : run (StrongHost.check) 7048 4 = true := by decide +kernel
private theorem hosts7052 : run (StrongHost.check) 7052 4 = true := by decide +kernel
private theorem hosts7056 : run (StrongHost.check) 7056 4 = true := by decide +kernel
private theorem hosts7060 : run (StrongHost.check) 7060 4 = true := by decide +kernel
private theorem hosts7064 : run (StrongHost.check) 7064 4 = true := by decide +kernel
private theorem hosts7068 : run (StrongHost.check) 7068 4 = true := by decide +kernel
private theorem hosts7072 : run (StrongHost.check) 7072 4 = true := by decide +kernel
private theorem hosts7076 : run (StrongHost.check) 7076 4 = true := by decide +kernel
private theorem hosts7080 : run (StrongHost.check) 7080 4 = true := by decide +kernel
private theorem hosts7084 : run (StrongHost.check) 7084 4 = true := by decide +kernel
private theorem hosts7088 : run (StrongHost.check) 7088 4 = true := by decide +kernel
private theorem hosts7092 : run (StrongHost.check) 7092 4 = true := by decide +kernel
private theorem hosts7096 : run (StrongHost.check) 7096 4 = true := by decide +kernel
private theorem hosts7100 : run (StrongHost.check) 7100 4 = true := by decide +kernel
theorem hosts : Span (StrongHost.check) 7040 7104 := (join (join (join (join (sound hosts7040) (sound hosts7044)) (join (sound hosts7048) (sound hosts7052))) (join (join (sound hosts7056) (sound hosts7060)) (join (sound hosts7064) (sound hosts7068)))) (join (join (join (sound hosts7072) (sound hosts7076)) (join (sound hosts7080) (sound hosts7084))) (join (join (sound hosts7088) (sound hosts7092)) (join (sound hosts7096) (sound hosts7100)))))
end TuranK4Minus.StrongChecks7.B110
