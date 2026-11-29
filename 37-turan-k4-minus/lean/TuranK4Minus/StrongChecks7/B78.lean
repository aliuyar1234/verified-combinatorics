import TuranK4Minus.StrongHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.StrongChecks7.B78
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts4992 : run (StrongHost.check) 4992 4 = true := by decide +kernel
private theorem hosts4996 : run (StrongHost.check) 4996 4 = true := by decide +kernel
private theorem hosts5000 : run (StrongHost.check) 5000 4 = true := by decide +kernel
private theorem hosts5004 : run (StrongHost.check) 5004 4 = true := by decide +kernel
private theorem hosts5008 : run (StrongHost.check) 5008 4 = true := by decide +kernel
private theorem hosts5012 : run (StrongHost.check) 5012 4 = true := by decide +kernel
private theorem hosts5016 : run (StrongHost.check) 5016 4 = true := by decide +kernel
private theorem hosts5020 : run (StrongHost.check) 5020 4 = true := by decide +kernel
private theorem hosts5024 : run (StrongHost.check) 5024 4 = true := by decide +kernel
private theorem hosts5028 : run (StrongHost.check) 5028 4 = true := by decide +kernel
private theorem hosts5032 : run (StrongHost.check) 5032 4 = true := by decide +kernel
private theorem hosts5036 : run (StrongHost.check) 5036 4 = true := by decide +kernel
private theorem hosts5040 : run (StrongHost.check) 5040 4 = true := by decide +kernel
private theorem hosts5044 : run (StrongHost.check) 5044 4 = true := by decide +kernel
private theorem hosts5048 : run (StrongHost.check) 5048 4 = true := by decide +kernel
private theorem hosts5052 : run (StrongHost.check) 5052 4 = true := by decide +kernel
theorem hosts : Span (StrongHost.check) 4992 5056 := (join (join (join (join (sound hosts4992) (sound hosts4996)) (join (sound hosts5000) (sound hosts5004))) (join (join (sound hosts5008) (sound hosts5012)) (join (sound hosts5016) (sound hosts5020)))) (join (join (join (sound hosts5024) (sound hosts5028)) (join (sound hosts5032) (sound hosts5036))) (join (join (sound hosts5040) (sound hosts5044)) (join (sound hosts5048) (sound hosts5052)))))
end TuranK4Minus.StrongChecks7.B78
