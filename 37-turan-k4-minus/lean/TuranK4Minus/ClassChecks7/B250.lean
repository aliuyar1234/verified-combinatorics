import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B250
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts8000 : run (FastHost.check) 8000 4 = true := by decide +kernel
private theorem hosts8004 : run (FastHost.check) 8004 4 = true := by decide +kernel
private theorem hosts8008 : run (FastHost.check) 8008 4 = true := by decide +kernel
private theorem hosts8012 : run (FastHost.check) 8012 4 = true := by decide +kernel
private theorem hosts8016 : run (FastHost.check) 8016 4 = true := by decide +kernel
private theorem hosts8020 : run (FastHost.check) 8020 4 = true := by decide +kernel
private theorem hosts8024 : run (FastHost.check) 8024 4 = true := by decide +kernel
private theorem hosts8028 : run (FastHost.check) 8028 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 8000 8032 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts8000) (sound hosts8004)) (join (sound hosts8008) (sound hosts8012))) (join (join (sound hosts8016) (sound hosts8020)) (join (sound hosts8024) (sound hosts8028)))) : Span (FastHost.check) 8000 8032) i lo hi
end TuranK4Minus.ClassChecks7.B250
