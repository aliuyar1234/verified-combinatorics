import TuranK4Minus.SixEval
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.SixChecks7.B5
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem roots20 : run (SixEval.check) 20 1 = true := by decide +kernel
private theorem roots21 : run (SixEval.check) 21 1 = true := by decide +kernel
private theorem roots22 : run (SixEval.check) 22 1 = true := by decide +kernel
private theorem roots23 : run (SixEval.check) 23 1 = true := by decide +kernel
theorem roots : Span (SixEval.check) 20 24 := (join (join (sound roots20) (sound roots21)) (join (sound roots22) (sound roots23)))
end TuranK4Minus.SixChecks7.B5
