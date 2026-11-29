import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B183
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts5856 : run (FastHost.check) 5856 4 = true := by decide +kernel
private theorem hosts5860 : run (FastHost.check) 5860 4 = true := by decide +kernel
private theorem hosts5864 : run (FastHost.check) 5864 4 = true := by decide +kernel
private theorem hosts5868 : run (FastHost.check) 5868 4 = true := by decide +kernel
private theorem hosts5872 : run (FastHost.check) 5872 4 = true := by decide +kernel
private theorem hosts5876 : run (FastHost.check) 5876 4 = true := by decide +kernel
private theorem hosts5880 : run (FastHost.check) 5880 4 = true := by decide +kernel
private theorem hosts5884 : run (FastHost.check) 5884 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 5856 5888 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts5856) (sound hosts5860)) (join (sound hosts5864) (sound hosts5868))) (join (join (sound hosts5872) (sound hosts5876)) (join (sound hosts5880) (sound hosts5884)))) : Span (FastHost.check) 5856 5888) i lo hi
end TuranK4Minus.ClassChecks7.B183
