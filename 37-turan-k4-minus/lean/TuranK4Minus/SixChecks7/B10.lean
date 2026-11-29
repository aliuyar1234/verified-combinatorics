import TuranK4Minus.SixEval
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.SixChecks7.B10
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem roots40 : run (SixEval.check) 40 1 = true := by decide +kernel
private theorem roots41 : run (SixEval.check) 41 1 = true := by decide +kernel
private theorem roots42 : run (SixEval.check) 42 1 = true := by decide +kernel
private theorem roots43 : run (SixEval.check) 43 1 = true := by decide +kernel
theorem roots : Span (SixEval.check) 40 44 := (join (join (sound roots40) (sound roots41)) (join (sound roots42) (sound roots43)))
end TuranK4Minus.SixChecks7.B10
