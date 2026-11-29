import TuranK4Minus.SixEval
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.SixChecks7.B8
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem roots32 : run (SixEval.check) 32 1 = true := by decide +kernel
private theorem roots33 : run (SixEval.check) 33 1 = true := by decide +kernel
private theorem roots34 : run (SixEval.check) 34 1 = true := by decide +kernel
private theorem roots35 : run (SixEval.check) 35 1 = true := by decide +kernel
theorem roots : Span (SixEval.check) 32 36 := (join (join (sound roots32) (sound roots33)) (join (sound roots34) (sound roots35)))
end TuranK4Minus.SixChecks7.B8
