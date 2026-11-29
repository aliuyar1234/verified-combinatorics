import TuranK4Minus.SixEval
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.SixChecks7.B7
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem roots28 : run (SixEval.check) 28 1 = true := by decide +kernel
private theorem roots29 : run (SixEval.check) 29 1 = true := by decide +kernel
private theorem roots30 : run (SixEval.check) 30 1 = true := by decide +kernel
private theorem roots31 : run (SixEval.check) 31 1 = true := by decide +kernel
theorem roots : Span (SixEval.check) 28 32 := (join (join (sound roots28) (sound roots29)) (join (sound roots30) (sound roots31)))
end TuranK4Minus.SixChecks7.B7
