import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B91
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts2912 : run (FastHost.check) 2912 4 = true := by decide +kernel
private theorem hosts2916 : run (FastHost.check) 2916 4 = true := by decide +kernel
private theorem hosts2920 : run (FastHost.check) 2920 4 = true := by decide +kernel
private theorem hosts2924 : run (FastHost.check) 2924 4 = true := by decide +kernel
private theorem hosts2928 : run (FastHost.check) 2928 4 = true := by decide +kernel
private theorem hosts2932 : run (FastHost.check) 2932 4 = true := by decide +kernel
private theorem hosts2936 : run (FastHost.check) 2936 4 = true := by decide +kernel
private theorem hosts2940 : run (FastHost.check) 2940 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 2912 2944 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts2912) (sound hosts2916)) (join (sound hosts2920) (sound hosts2924))) (join (join (sound hosts2928) (sound hosts2932)) (join (sound hosts2936) (sound hosts2940)))) : Span (FastHost.check) 2912 2944) i lo hi
end TuranK4Minus.ClassChecks7.B91
