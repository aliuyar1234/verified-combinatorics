import TuranK4Minus.StrongHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.StrongChecks7.B32
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts2048 : run (StrongHost.check) 2048 4 = true := by decide +kernel
private theorem hosts2052 : run (StrongHost.check) 2052 4 = true := by decide +kernel
private theorem hosts2056 : run (StrongHost.check) 2056 4 = true := by decide +kernel
private theorem hosts2060 : run (StrongHost.check) 2060 4 = true := by decide +kernel
private theorem hosts2064 : run (StrongHost.check) 2064 4 = true := by decide +kernel
private theorem hosts2068 : run (StrongHost.check) 2068 4 = true := by decide +kernel
private theorem hosts2072 : run (StrongHost.check) 2072 4 = true := by decide +kernel
private theorem hosts2076 : run (StrongHost.check) 2076 4 = true := by decide +kernel
private theorem hosts2080 : run (StrongHost.check) 2080 4 = true := by decide +kernel
private theorem hosts2084 : run (StrongHost.check) 2084 4 = true := by decide +kernel
private theorem hosts2088 : run (StrongHost.check) 2088 4 = true := by decide +kernel
private theorem hosts2092 : run (StrongHost.check) 2092 4 = true := by decide +kernel
private theorem hosts2096 : run (StrongHost.check) 2096 4 = true := by decide +kernel
private theorem hosts2100 : run (StrongHost.check) 2100 4 = true := by decide +kernel
private theorem hosts2104 : run (StrongHost.check) 2104 4 = true := by decide +kernel
private theorem hosts2108 : run (StrongHost.check) 2108 4 = true := by decide +kernel
theorem hosts : Span (StrongHost.check) 2048 2112 := (join (join (join (join (sound hosts2048) (sound hosts2052)) (join (sound hosts2056) (sound hosts2060))) (join (join (sound hosts2064) (sound hosts2068)) (join (sound hosts2072) (sound hosts2076)))) (join (join (join (sound hosts2080) (sound hosts2084)) (join (sound hosts2088) (sound hosts2092))) (join (join (sound hosts2096) (sound hosts2100)) (join (sound hosts2104) (sound hosts2108)))))
end TuranK4Minus.StrongChecks7.B32
