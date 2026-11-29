import TuranK4Minus.SixEval
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.SixChecks7.B22
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem roots88 : run (SixEval.check) 88 1 = true := by decide +kernel
private theorem roots89 : run (SixEval.check) 89 1 = true := by decide +kernel
private theorem roots90 : run (SixEval.check) 90 1 = true := by decide +kernel
private theorem roots91 : run (SixEval.check) 91 1 = true := by decide +kernel
theorem roots : Span (SixEval.check) 88 92 := (join (join (sound roots88) (sound roots89)) (join (sound roots90) (sound roots91)))
end TuranK4Minus.SixChecks7.B22
