import TuranK4Minus.SixEval
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.SixChecks7.B17
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem roots68 : run (SixEval.check) 68 1 = true := by decide +kernel
private theorem roots69 : run (SixEval.check) 69 1 = true := by decide +kernel
private theorem roots70 : run (SixEval.check) 70 1 = true := by decide +kernel
private theorem roots71 : run (SixEval.check) 71 1 = true := by decide +kernel
theorem roots : Span (SixEval.check) 68 72 := (join (join (sound roots68) (sound roots69)) (join (sound roots70) (sound roots71)))
end TuranK4Minus.SixChecks7.B17
