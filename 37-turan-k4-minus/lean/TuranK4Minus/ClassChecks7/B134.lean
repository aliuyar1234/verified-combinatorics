import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B134
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts4288 : run (FastHost.check) 4288 4 = true := by decide +kernel
private theorem hosts4292 : run (FastHost.check) 4292 4 = true := by decide +kernel
private theorem hosts4296 : run (FastHost.check) 4296 4 = true := by decide +kernel
private theorem hosts4300 : run (FastHost.check) 4300 4 = true := by decide +kernel
private theorem hosts4304 : run (FastHost.check) 4304 4 = true := by decide +kernel
private theorem hosts4308 : run (FastHost.check) 4308 4 = true := by decide +kernel
private theorem hosts4312 : run (FastHost.check) 4312 4 = true := by decide +kernel
private theorem hosts4316 : run (FastHost.check) 4316 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 4288 4320 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts4288) (sound hosts4292)) (join (sound hosts4296) (sound hosts4300))) (join (join (sound hosts4304) (sound hosts4308)) (join (sound hosts4312) (sound hosts4316)))) : Span (FastHost.check) 4288 4320) i lo hi
end TuranK4Minus.ClassChecks7.B134
