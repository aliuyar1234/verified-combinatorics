import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B215
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts6880 : run (FastHost.check) 6880 4 = true := by decide +kernel
private theorem hosts6884 : run (FastHost.check) 6884 4 = true := by decide +kernel
private theorem hosts6888 : run (FastHost.check) 6888 4 = true := by decide +kernel
private theorem hosts6892 : run (FastHost.check) 6892 4 = true := by decide +kernel
private theorem hosts6896 : run (FastHost.check) 6896 4 = true := by decide +kernel
private theorem hosts6900 : run (FastHost.check) 6900 4 = true := by decide +kernel
private theorem hosts6904 : run (FastHost.check) 6904 4 = true := by decide +kernel
private theorem hosts6908 : run (FastHost.check) 6908 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 6880 6912 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts6880) (sound hosts6884)) (join (sound hosts6888) (sound hosts6892))) (join (join (sound hosts6896) (sound hosts6900)) (join (sound hosts6904) (sound hosts6908)))) : Span (FastHost.check) 6880 6912) i lo hi
end TuranK4Minus.ClassChecks7.B215
