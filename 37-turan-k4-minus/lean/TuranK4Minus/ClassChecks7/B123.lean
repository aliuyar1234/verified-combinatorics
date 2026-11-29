import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B123
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts3936 : run (FastHost.check) 3936 4 = true := by decide +kernel
private theorem hosts3940 : run (FastHost.check) 3940 4 = true := by decide +kernel
private theorem hosts3944 : run (FastHost.check) 3944 4 = true := by decide +kernel
private theorem hosts3948 : run (FastHost.check) 3948 4 = true := by decide +kernel
private theorem hosts3952 : run (FastHost.check) 3952 4 = true := by decide +kernel
private theorem hosts3956 : run (FastHost.check) 3956 4 = true := by decide +kernel
private theorem hosts3960 : run (FastHost.check) 3960 4 = true := by decide +kernel
private theorem hosts3964 : run (FastHost.check) 3964 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 3936 3968 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts3936) (sound hosts3940)) (join (sound hosts3944) (sound hosts3948))) (join (join (sound hosts3952) (sound hosts3956)) (join (sound hosts3960) (sound hosts3964)))) : Span (FastHost.check) 3936 3968) i lo hi
end TuranK4Minus.ClassChecks7.B123
