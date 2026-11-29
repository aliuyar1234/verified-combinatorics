import TuranK4Minus.StrongHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.StrongChecks7.B125
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts8000 : run (StrongHost.check) 8000 4 = true := by decide +kernel
private theorem hosts8004 : run (StrongHost.check) 8004 4 = true := by decide +kernel
private theorem hosts8008 : run (StrongHost.check) 8008 4 = true := by decide +kernel
private theorem hosts8012 : run (StrongHost.check) 8012 4 = true := by decide +kernel
private theorem hosts8016 : run (StrongHost.check) 8016 4 = true := by decide +kernel
private theorem hosts8020 : run (StrongHost.check) 8020 4 = true := by decide +kernel
private theorem hosts8024 : run (StrongHost.check) 8024 4 = true := by decide +kernel
private theorem hosts8028 : run (StrongHost.check) 8028 4 = true := by decide +kernel
private theorem hosts8032 : run (StrongHost.check) 8032 4 = true := by decide +kernel
private theorem hosts8036 : run (StrongHost.check) 8036 4 = true := by decide +kernel
private theorem hosts8040 : run (StrongHost.check) 8040 4 = true := by decide +kernel
private theorem hosts8044 : run (StrongHost.check) 8044 4 = true := by decide +kernel
private theorem hosts8048 : run (StrongHost.check) 8048 4 = true := by decide +kernel
private theorem hosts8052 : run (StrongHost.check) 8052 4 = true := by decide +kernel
private theorem hosts8056 : run (StrongHost.check) 8056 4 = true := by decide +kernel
private theorem hosts8060 : run (StrongHost.check) 8060 4 = true := by decide +kernel
theorem hosts : Span (StrongHost.check) 8000 8064 := (join (join (join (join (sound hosts8000) (sound hosts8004)) (join (sound hosts8008) (sound hosts8012))) (join (join (sound hosts8016) (sound hosts8020)) (join (sound hosts8024) (sound hosts8028)))) (join (join (join (sound hosts8032) (sound hosts8036)) (join (sound hosts8040) (sound hosts8044))) (join (join (sound hosts8048) (sound hosts8052)) (join (sound hosts8056) (sound hosts8060)))))
end TuranK4Minus.StrongChecks7.B125
