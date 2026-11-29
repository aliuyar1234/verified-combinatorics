import TuranK4Minus.SixEval
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.SixChecks7.B1
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem roots4 : run (SixEval.check) 4 1 = true := by decide +kernel
private theorem roots5 : run (SixEval.check) 5 1 = true := by decide +kernel
private theorem roots6 : run (SixEval.check) 6 1 = true := by decide +kernel
private theorem roots7 : run (SixEval.check) 7 1 = true := by decide +kernel
theorem roots : Span (SixEval.check) 4 8 := (join (join (sound roots4) (sound roots5)) (join (sound roots6) (sound roots7)))
end TuranK4Minus.SixChecks7.B1
