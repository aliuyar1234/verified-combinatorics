import TuranK4Minus.SixEval
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.SixChecks7.B26
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem roots104 : run (SixEval.check) 104 1 = true := by decide +kernel
private theorem roots105 : run (SixEval.check) 105 1 = true := by decide +kernel
theorem roots : Span (SixEval.check) 104 106 := (join (sound roots104) (sound roots105))
end TuranK4Minus.SixChecks7.B26
