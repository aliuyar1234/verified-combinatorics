import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B245
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts7840 : run (FastHost.check) 7840 4 = true := by decide +kernel
private theorem hosts7844 : run (FastHost.check) 7844 4 = true := by decide +kernel
private theorem hosts7848 : run (FastHost.check) 7848 4 = true := by decide +kernel
private theorem hosts7852 : run (FastHost.check) 7852 4 = true := by decide +kernel
private theorem hosts7856 : run (FastHost.check) 7856 4 = true := by decide +kernel
private theorem hosts7860 : run (FastHost.check) 7860 4 = true := by decide +kernel
private theorem hosts7864 : run (FastHost.check) 7864 4 = true := by decide +kernel
private theorem hosts7868 : run (FastHost.check) 7868 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 7840 7872 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts7840) (sound hosts7844)) (join (sound hosts7848) (sound hosts7852))) (join (join (sound hosts7856) (sound hosts7860)) (join (sound hosts7864) (sound hosts7868)))) : Span (FastHost.check) 7840 7872) i lo hi
end TuranK4Minus.ClassChecks7.B245
