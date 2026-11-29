import TuranK4Minus.SixEval
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.SixChecks7.B14
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem roots56 : run (SixEval.check) 56 1 = true := by decide +kernel
private theorem roots57 : run (SixEval.check) 57 1 = true := by decide +kernel
private theorem roots58 : run (SixEval.check) 58 1 = true := by decide +kernel
private theorem roots59 : run (SixEval.check) 59 1 = true := by decide +kernel
theorem roots : Span (SixEval.check) 56 60 := (join (join (sound roots56) (sound roots57)) (join (sound roots58) (sound roots59)))
end TuranK4Minus.SixChecks7.B14
