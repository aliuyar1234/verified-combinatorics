import TuranK4Minus.SixEval
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.SixChecks7.B2
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem roots8 : run (SixEval.check) 8 1 = true := by decide +kernel
private theorem roots9 : run (SixEval.check) 9 1 = true := by decide +kernel
private theorem roots10 : run (SixEval.check) 10 1 = true := by decide +kernel
private theorem roots11 : run (SixEval.check) 11 1 = true := by decide +kernel
theorem roots : Span (SixEval.check) 8 12 := (join (join (sound roots8) (sound roots9)) (join (sound roots10) (sound roots11)))
end TuranK4Minus.SixChecks7.B2
