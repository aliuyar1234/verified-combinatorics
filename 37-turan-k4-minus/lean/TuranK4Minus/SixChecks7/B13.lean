import TuranK4Minus.SixEval
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.SixChecks7.B13
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem roots52 : run (SixEval.check) 52 1 = true := by decide +kernel
private theorem roots53 : run (SixEval.check) 53 1 = true := by decide +kernel
private theorem roots54 : run (SixEval.check) 54 1 = true := by decide +kernel
private theorem roots55 : run (SixEval.check) 55 1 = true := by decide +kernel
theorem roots : Span (SixEval.check) 52 56 := (join (join (sound roots52) (sound roots53)) (join (sound roots54) (sound roots55)))
end TuranK4Minus.SixChecks7.B13
