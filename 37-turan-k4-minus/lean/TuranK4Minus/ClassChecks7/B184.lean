import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B184
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts5888 : run (FastHost.check) 5888 4 = true := by decide +kernel
private theorem hosts5892 : run (FastHost.check) 5892 4 = true := by decide +kernel
private theorem hosts5896 : run (FastHost.check) 5896 4 = true := by decide +kernel
private theorem hosts5900 : run (FastHost.check) 5900 4 = true := by decide +kernel
private theorem hosts5904 : run (FastHost.check) 5904 4 = true := by decide +kernel
private theorem hosts5908 : run (FastHost.check) 5908 4 = true := by decide +kernel
private theorem hosts5912 : run (FastHost.check) 5912 4 = true := by decide +kernel
private theorem hosts5916 : run (FastHost.check) 5916 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 5888 5920 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts5888) (sound hosts5892)) (join (sound hosts5896) (sound hosts5900))) (join (join (sound hosts5904) (sound hosts5908)) (join (sound hosts5912) (sound hosts5916)))) : Span (FastHost.check) 5888 5920) i lo hi
end TuranK4Minus.ClassChecks7.B184
