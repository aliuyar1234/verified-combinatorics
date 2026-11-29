import TuranK4Minus.SixEval
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.SixChecks7.B4
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem roots16 : run (SixEval.check) 16 1 = true := by decide +kernel
private theorem roots17 : run (SixEval.check) 17 1 = true := by decide +kernel
private theorem roots18 : run (SixEval.check) 18 1 = true := by decide +kernel
private theorem roots19 : run (SixEval.check) 19 1 = true := by decide +kernel
theorem roots : Span (SixEval.check) 16 20 := (join (join (sound roots16) (sound roots17)) (join (sound roots18) (sound roots19)))
end TuranK4Minus.SixChecks7.B4
