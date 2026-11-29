import TuranK4Minus.StrongHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.StrongChecks7.B93
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts5952 : run (StrongHost.check) 5952 4 = true := by decide +kernel
private theorem hosts5956 : run (StrongHost.check) 5956 4 = true := by decide +kernel
private theorem hosts5960 : run (StrongHost.check) 5960 4 = true := by decide +kernel
private theorem hosts5964 : run (StrongHost.check) 5964 4 = true := by decide +kernel
private theorem hosts5968 : run (StrongHost.check) 5968 4 = true := by decide +kernel
private theorem hosts5972 : run (StrongHost.check) 5972 4 = true := by decide +kernel
private theorem hosts5976 : run (StrongHost.check) 5976 4 = true := by decide +kernel
private theorem hosts5980 : run (StrongHost.check) 5980 4 = true := by decide +kernel
private theorem hosts5984 : run (StrongHost.check) 5984 4 = true := by decide +kernel
private theorem hosts5988 : run (StrongHost.check) 5988 4 = true := by decide +kernel
private theorem hosts5992 : run (StrongHost.check) 5992 4 = true := by decide +kernel
private theorem hosts5996 : run (StrongHost.check) 5996 4 = true := by decide +kernel
private theorem hosts6000 : run (StrongHost.check) 6000 4 = true := by decide +kernel
private theorem hosts6004 : run (StrongHost.check) 6004 4 = true := by decide +kernel
private theorem hosts6008 : run (StrongHost.check) 6008 4 = true := by decide +kernel
private theorem hosts6012 : run (StrongHost.check) 6012 4 = true := by decide +kernel
theorem hosts : Span (StrongHost.check) 5952 6016 := (join (join (join (join (sound hosts5952) (sound hosts5956)) (join (sound hosts5960) (sound hosts5964))) (join (join (sound hosts5968) (sound hosts5972)) (join (sound hosts5976) (sound hosts5980)))) (join (join (join (sound hosts5984) (sound hosts5988)) (join (sound hosts5992) (sound hosts5996))) (join (join (sound hosts6000) (sound hosts6004)) (join (sound hosts6008) (sound hosts6012)))))
end TuranK4Minus.StrongChecks7.B93
