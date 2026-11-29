import TuranK4Minus.SixEval
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.SixChecks7.B12
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem roots48 : run (SixEval.check) 48 1 = true := by decide +kernel
private theorem roots49 : run (SixEval.check) 49 1 = true := by decide +kernel
private theorem roots50 : run (SixEval.check) 50 1 = true := by decide +kernel
private theorem roots51 : run (SixEval.check) 51 1 = true := by decide +kernel
theorem roots : Span (SixEval.check) 48 52 := (join (join (sound roots48) (sound roots49)) (join (sound roots50) (sound roots51)))
end TuranK4Minus.SixChecks7.B12
