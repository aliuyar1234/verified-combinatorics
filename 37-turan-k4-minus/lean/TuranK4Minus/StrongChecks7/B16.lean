import TuranK4Minus.StrongHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.StrongChecks7.B16
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts1024 : run (StrongHost.check) 1024 4 = true := by decide +kernel
private theorem hosts1028 : run (StrongHost.check) 1028 4 = true := by decide +kernel
private theorem hosts1032 : run (StrongHost.check) 1032 4 = true := by decide +kernel
private theorem hosts1036 : run (StrongHost.check) 1036 4 = true := by decide +kernel
private theorem hosts1040 : run (StrongHost.check) 1040 4 = true := by decide +kernel
private theorem hosts1044 : run (StrongHost.check) 1044 4 = true := by decide +kernel
private theorem hosts1048 : run (StrongHost.check) 1048 4 = true := by decide +kernel
private theorem hosts1052 : run (StrongHost.check) 1052 4 = true := by decide +kernel
private theorem hosts1056 : run (StrongHost.check) 1056 4 = true := by decide +kernel
private theorem hosts1060 : run (StrongHost.check) 1060 4 = true := by decide +kernel
private theorem hosts1064 : run (StrongHost.check) 1064 4 = true := by decide +kernel
private theorem hosts1068 : run (StrongHost.check) 1068 4 = true := by decide +kernel
private theorem hosts1072 : run (StrongHost.check) 1072 4 = true := by decide +kernel
private theorem hosts1076 : run (StrongHost.check) 1076 4 = true := by decide +kernel
private theorem hosts1080 : run (StrongHost.check) 1080 4 = true := by decide +kernel
private theorem hosts1084 : run (StrongHost.check) 1084 4 = true := by decide +kernel
theorem hosts : Span (StrongHost.check) 1024 1088 := (join (join (join (join (sound hosts1024) (sound hosts1028)) (join (sound hosts1032) (sound hosts1036))) (join (join (sound hosts1040) (sound hosts1044)) (join (sound hosts1048) (sound hosts1052)))) (join (join (join (sound hosts1056) (sound hosts1060)) (join (sound hosts1064) (sound hosts1068))) (join (join (sound hosts1072) (sound hosts1076)) (join (sound hosts1080) (sound hosts1084)))))
end TuranK4Minus.StrongChecks7.B16
