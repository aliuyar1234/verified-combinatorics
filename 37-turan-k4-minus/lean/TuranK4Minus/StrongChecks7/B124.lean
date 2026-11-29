import TuranK4Minus.StrongHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.StrongChecks7.B124
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts7936 : run (StrongHost.check) 7936 4 = true := by decide +kernel
private theorem hosts7940 : run (StrongHost.check) 7940 4 = true := by decide +kernel
private theorem hosts7944 : run (StrongHost.check) 7944 4 = true := by decide +kernel
private theorem hosts7948 : run (StrongHost.check) 7948 4 = true := by decide +kernel
private theorem hosts7952 : run (StrongHost.check) 7952 4 = true := by decide +kernel
private theorem hosts7956 : run (StrongHost.check) 7956 4 = true := by decide +kernel
private theorem hosts7960 : run (StrongHost.check) 7960 4 = true := by decide +kernel
private theorem hosts7964 : run (StrongHost.check) 7964 4 = true := by decide +kernel
private theorem hosts7968 : run (StrongHost.check) 7968 4 = true := by decide +kernel
private theorem hosts7972 : run (StrongHost.check) 7972 4 = true := by decide +kernel
private theorem hosts7976 : run (StrongHost.check) 7976 4 = true := by decide +kernel
private theorem hosts7980 : run (StrongHost.check) 7980 4 = true := by decide +kernel
private theorem hosts7984 : run (StrongHost.check) 7984 4 = true := by decide +kernel
private theorem hosts7988 : run (StrongHost.check) 7988 4 = true := by decide +kernel
private theorem hosts7992 : run (StrongHost.check) 7992 4 = true := by decide +kernel
private theorem hosts7996 : run (StrongHost.check) 7996 4 = true := by decide +kernel
theorem hosts : Span (StrongHost.check) 7936 8000 := (join (join (join (join (sound hosts7936) (sound hosts7940)) (join (sound hosts7944) (sound hosts7948))) (join (join (sound hosts7952) (sound hosts7956)) (join (sound hosts7960) (sound hosts7964)))) (join (join (join (sound hosts7968) (sound hosts7972)) (join (sound hosts7976) (sound hosts7980))) (join (join (sound hosts7984) (sound hosts7988)) (join (sound hosts7992) (sound hosts7996)))))
end TuranK4Minus.StrongChecks7.B124
