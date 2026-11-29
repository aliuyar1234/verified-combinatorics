import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B119
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts3808 : run (FastHost.check) 3808 4 = true := by decide +kernel
private theorem hosts3812 : run (FastHost.check) 3812 4 = true := by decide +kernel
private theorem hosts3816 : run (FastHost.check) 3816 4 = true := by decide +kernel
private theorem hosts3820 : run (FastHost.check) 3820 4 = true := by decide +kernel
private theorem hosts3824 : run (FastHost.check) 3824 4 = true := by decide +kernel
private theorem hosts3828 : run (FastHost.check) 3828 4 = true := by decide +kernel
private theorem hosts3832 : run (FastHost.check) 3832 4 = true := by decide +kernel
private theorem hosts3836 : run (FastHost.check) 3836 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 3808 3840 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts3808) (sound hosts3812)) (join (sound hosts3816) (sound hosts3820))) (join (join (sound hosts3824) (sound hosts3828)) (join (sound hosts3832) (sound hosts3836)))) : Span (FastHost.check) 3808 3840) i lo hi
end TuranK4Minus.ClassChecks7.B119
