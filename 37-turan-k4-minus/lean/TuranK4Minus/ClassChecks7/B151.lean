import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B151
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts4832 : run (FastHost.check) 4832 4 = true := by decide +kernel
private theorem hosts4836 : run (FastHost.check) 4836 4 = true := by decide +kernel
private theorem hosts4840 : run (FastHost.check) 4840 4 = true := by decide +kernel
private theorem hosts4844 : run (FastHost.check) 4844 4 = true := by decide +kernel
private theorem hosts4848 : run (FastHost.check) 4848 4 = true := by decide +kernel
private theorem hosts4852 : run (FastHost.check) 4852 4 = true := by decide +kernel
private theorem hosts4856 : run (FastHost.check) 4856 4 = true := by decide +kernel
private theorem hosts4860 : run (FastHost.check) 4860 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 4832 4864 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts4832) (sound hosts4836)) (join (sound hosts4840) (sound hosts4844))) (join (join (sound hosts4848) (sound hosts4852)) (join (sound hosts4856) (sound hosts4860)))) : Span (FastHost.check) 4832 4864) i lo hi
end TuranK4Minus.ClassChecks7.B151
