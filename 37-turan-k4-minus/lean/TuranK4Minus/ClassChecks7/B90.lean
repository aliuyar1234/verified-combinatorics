import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B90
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts2880 : run (FastHost.check) 2880 4 = true := by decide +kernel
private theorem hosts2884 : run (FastHost.check) 2884 4 = true := by decide +kernel
private theorem hosts2888 : run (FastHost.check) 2888 4 = true := by decide +kernel
private theorem hosts2892 : run (FastHost.check) 2892 4 = true := by decide +kernel
private theorem hosts2896 : run (FastHost.check) 2896 4 = true := by decide +kernel
private theorem hosts2900 : run (FastHost.check) 2900 4 = true := by decide +kernel
private theorem hosts2904 : run (FastHost.check) 2904 4 = true := by decide +kernel
private theorem hosts2908 : run (FastHost.check) 2908 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 2880 2912 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts2880) (sound hosts2884)) (join (sound hosts2888) (sound hosts2892))) (join (join (sound hosts2896) (sound hosts2900)) (join (sound hosts2904) (sound hosts2908)))) : Span (FastHost.check) 2880 2912) i lo hi
end TuranK4Minus.ClassChecks7.B90
