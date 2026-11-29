import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B152
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts4864 : run (FastHost.check) 4864 4 = true := by decide +kernel
private theorem hosts4868 : run (FastHost.check) 4868 4 = true := by decide +kernel
private theorem hosts4872 : run (FastHost.check) 4872 4 = true := by decide +kernel
private theorem hosts4876 : run (FastHost.check) 4876 4 = true := by decide +kernel
private theorem hosts4880 : run (FastHost.check) 4880 4 = true := by decide +kernel
private theorem hosts4884 : run (FastHost.check) 4884 4 = true := by decide +kernel
private theorem hosts4888 : run (FastHost.check) 4888 4 = true := by decide +kernel
private theorem hosts4892 : run (FastHost.check) 4892 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 4864 4896 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts4864) (sound hosts4868)) (join (sound hosts4872) (sound hosts4876))) (join (join (sound hosts4880) (sound hosts4884)) (join (sound hosts4888) (sound hosts4892)))) : Span (FastHost.check) 4864 4896) i lo hi
end TuranK4Minus.ClassChecks7.B152
