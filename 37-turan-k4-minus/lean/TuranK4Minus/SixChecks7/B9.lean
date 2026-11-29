import TuranK4Minus.SixEval
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.SixChecks7.B9
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem roots36 : run (SixEval.check) 36 1 = true := by decide +kernel
private theorem roots37 : run (SixEval.check) 37 1 = true := by decide +kernel
private theorem roots38 : run (SixEval.check) 38 1 = true := by decide +kernel
private theorem roots39 : run (SixEval.check) 39 1 = true := by decide +kernel
theorem roots : Span (SixEval.check) 36 40 := (join (join (sound roots36) (sound roots37)) (join (sound roots38) (sound roots39)))
end TuranK4Minus.SixChecks7.B9
