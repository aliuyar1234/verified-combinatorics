import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B92
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts2944 : run (FastHost.check) 2944 4 = true := by decide +kernel
private theorem hosts2948 : run (FastHost.check) 2948 4 = true := by decide +kernel
private theorem hosts2952 : run (FastHost.check) 2952 4 = true := by decide +kernel
private theorem hosts2956 : run (FastHost.check) 2956 4 = true := by decide +kernel
private theorem hosts2960 : run (FastHost.check) 2960 4 = true := by decide +kernel
private theorem hosts2964 : run (FastHost.check) 2964 4 = true := by decide +kernel
private theorem hosts2968 : run (FastHost.check) 2968 4 = true := by decide +kernel
private theorem hosts2972 : run (FastHost.check) 2972 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 2944 2976 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts2944) (sound hosts2948)) (join (sound hosts2952) (sound hosts2956))) (join (join (sound hosts2960) (sound hosts2964)) (join (sound hosts2968) (sound hosts2972)))) : Span (FastHost.check) 2944 2976) i lo hi
end TuranK4Minus.ClassChecks7.B92
