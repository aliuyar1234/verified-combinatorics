import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B121
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts3872 : run (FastHost.check) 3872 4 = true := by decide +kernel
private theorem hosts3876 : run (FastHost.check) 3876 4 = true := by decide +kernel
private theorem hosts3880 : run (FastHost.check) 3880 4 = true := by decide +kernel
private theorem hosts3884 : run (FastHost.check) 3884 4 = true := by decide +kernel
private theorem hosts3888 : run (FastHost.check) 3888 4 = true := by decide +kernel
private theorem hosts3892 : run (FastHost.check) 3892 4 = true := by decide +kernel
private theorem hosts3896 : run (FastHost.check) 3896 4 = true := by decide +kernel
private theorem hosts3900 : run (FastHost.check) 3900 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 3872 3904 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts3872) (sound hosts3876)) (join (sound hosts3880) (sound hosts3884))) (join (join (sound hosts3888) (sound hosts3892)) (join (sound hosts3896) (sound hosts3900)))) : Span (FastHost.check) 3872 3904) i lo hi
end TuranK4Minus.ClassChecks7.B121
