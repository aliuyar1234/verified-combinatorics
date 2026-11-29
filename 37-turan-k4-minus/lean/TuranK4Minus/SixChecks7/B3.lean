import TuranK4Minus.SixEval
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.SixChecks7.B3
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem roots12 : run (SixEval.check) 12 1 = true := by decide +kernel
private theorem roots13 : run (SixEval.check) 13 1 = true := by decide +kernel
private theorem roots14 : run (SixEval.check) 14 1 = true := by decide +kernel
private theorem roots15 : run (SixEval.check) 15 1 = true := by decide +kernel
theorem roots : Span (SixEval.check) 12 16 := (join (join (sound roots12) (sound roots13)) (join (sound roots14) (sound roots15)))
end TuranK4Minus.SixChecks7.B3
