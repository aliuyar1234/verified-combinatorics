import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B248
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts7936 : run (FastHost.check) 7936 4 = true := by decide +kernel
private theorem hosts7940 : run (FastHost.check) 7940 4 = true := by decide +kernel
private theorem hosts7944 : run (FastHost.check) 7944 4 = true := by decide +kernel
private theorem hosts7948 : run (FastHost.check) 7948 4 = true := by decide +kernel
private theorem hosts7952 : run (FastHost.check) 7952 4 = true := by decide +kernel
private theorem hosts7956 : run (FastHost.check) 7956 4 = true := by decide +kernel
private theorem hosts7960 : run (FastHost.check) 7960 4 = true := by decide +kernel
private theorem hosts7964 : run (FastHost.check) 7964 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 7936 7968 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts7936) (sound hosts7940)) (join (sound hosts7944) (sound hosts7948))) (join (join (sound hosts7952) (sound hosts7956)) (join (sound hosts7960) (sound hosts7964)))) : Span (FastHost.check) 7936 7968) i lo hi
end TuranK4Minus.ClassChecks7.B248
