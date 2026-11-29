import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B122
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts3904 : run (FastHost.check) 3904 4 = true := by decide +kernel
private theorem hosts3908 : run (FastHost.check) 3908 4 = true := by decide +kernel
private theorem hosts3912 : run (FastHost.check) 3912 4 = true := by decide +kernel
private theorem hosts3916 : run (FastHost.check) 3916 4 = true := by decide +kernel
private theorem hosts3920 : run (FastHost.check) 3920 4 = true := by decide +kernel
private theorem hosts3924 : run (FastHost.check) 3924 4 = true := by decide +kernel
private theorem hosts3928 : run (FastHost.check) 3928 4 = true := by decide +kernel
private theorem hosts3932 : run (FastHost.check) 3932 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 3904 3936 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts3904) (sound hosts3908)) (join (sound hosts3912) (sound hosts3916))) (join (join (sound hosts3920) (sound hosts3924)) (join (sound hosts3928) (sound hosts3932)))) : Span (FastHost.check) 3904 3936) i lo hi
end TuranK4Minus.ClassChecks7.B122
