import TuranK4Minus.StrongHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.StrongChecks7.B15
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts960 : run (StrongHost.check) 960 4 = true := by decide +kernel
private theorem hosts964 : run (StrongHost.check) 964 4 = true := by decide +kernel
private theorem hosts968 : run (StrongHost.check) 968 4 = true := by decide +kernel
private theorem hosts972 : run (StrongHost.check) 972 4 = true := by decide +kernel
private theorem hosts976 : run (StrongHost.check) 976 4 = true := by decide +kernel
private theorem hosts980 : run (StrongHost.check) 980 4 = true := by decide +kernel
private theorem hosts984 : run (StrongHost.check) 984 4 = true := by decide +kernel
private theorem hosts988 : run (StrongHost.check) 988 4 = true := by decide +kernel
private theorem hosts992 : run (StrongHost.check) 992 4 = true := by decide +kernel
private theorem hosts996 : run (StrongHost.check) 996 4 = true := by decide +kernel
private theorem hosts1000 : run (StrongHost.check) 1000 4 = true := by decide +kernel
private theorem hosts1004 : run (StrongHost.check) 1004 4 = true := by decide +kernel
private theorem hosts1008 : run (StrongHost.check) 1008 4 = true := by decide +kernel
private theorem hosts1012 : run (StrongHost.check) 1012 4 = true := by decide +kernel
private theorem hosts1016 : run (StrongHost.check) 1016 4 = true := by decide +kernel
private theorem hosts1020 : run (StrongHost.check) 1020 4 = true := by decide +kernel
theorem hosts : Span (StrongHost.check) 960 1024 := (join (join (join (join (sound hosts960) (sound hosts964)) (join (sound hosts968) (sound hosts972))) (join (join (sound hosts976) (sound hosts980)) (join (sound hosts984) (sound hosts988)))) (join (join (join (sound hosts992) (sound hosts996)) (join (sound hosts1000) (sound hosts1004))) (join (join (sound hosts1008) (sound hosts1012)) (join (sound hosts1016) (sound hosts1020)))))
end TuranK4Minus.StrongChecks7.B15
