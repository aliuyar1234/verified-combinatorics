import TuranK4Minus.SixEval
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.SixChecks7.B21
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem roots84 : run (SixEval.check) 84 1 = true := by decide +kernel
private theorem roots85 : run (SixEval.check) 85 1 = true := by decide +kernel
private theorem roots86 : run (SixEval.check) 86 1 = true := by decide +kernel
private theorem roots87 : run (SixEval.check) 87 1 = true := by decide +kernel
theorem roots : Span (SixEval.check) 84 88 := (join (join (sound roots84) (sound roots85)) (join (sound roots86) (sound roots87)))
end TuranK4Minus.SixChecks7.B21
