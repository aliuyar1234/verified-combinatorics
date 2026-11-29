import TuranK4Minus.StrongHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.StrongChecks7.B126
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts8064 : run (StrongHost.check) 8064 4 = true := by decide +kernel
private theorem hosts8068 : run (StrongHost.check) 8068 4 = true := by decide +kernel
private theorem hosts8072 : run (StrongHost.check) 8072 4 = true := by decide +kernel
private theorem hosts8076 : run (StrongHost.check) 8076 4 = true := by decide +kernel
private theorem hosts8080 : run (StrongHost.check) 8080 4 = true := by decide +kernel
private theorem hosts8084 : run (StrongHost.check) 8084 4 = true := by decide +kernel
private theorem hosts8088 : run (StrongHost.check) 8088 4 = true := by decide +kernel
private theorem hosts8092 : run (StrongHost.check) 8092 4 = true := by decide +kernel
private theorem hosts8096 : run (StrongHost.check) 8096 4 = true := by decide +kernel
private theorem hosts8100 : run (StrongHost.check) 8100 4 = true := by decide +kernel
private theorem hosts8104 : run (StrongHost.check) 8104 4 = true := by decide +kernel
private theorem hosts8108 : run (StrongHost.check) 8108 4 = true := by decide +kernel
private theorem hosts8112 : run (StrongHost.check) 8112 4 = true := by decide +kernel
private theorem hosts8116 : run (StrongHost.check) 8116 4 = true := by decide +kernel
private theorem hosts8120 : run (StrongHost.check) 8120 4 = true := by decide +kernel
private theorem hosts8124 : run (StrongHost.check) 8124 4 = true := by decide +kernel
theorem hosts : Span (StrongHost.check) 8064 8128 := (join (join (join (join (sound hosts8064) (sound hosts8068)) (join (sound hosts8072) (sound hosts8076))) (join (join (sound hosts8080) (sound hosts8084)) (join (sound hosts8088) (sound hosts8092)))) (join (join (join (sound hosts8096) (sound hosts8100)) (join (sound hosts8104) (sound hosts8108))) (join (join (sound hosts8112) (sound hosts8116)) (join (sound hosts8120) (sound hosts8124)))))
end TuranK4Minus.StrongChecks7.B126
