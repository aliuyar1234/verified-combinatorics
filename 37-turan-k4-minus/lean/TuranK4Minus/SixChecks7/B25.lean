import TuranK4Minus.SixEval
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.SixChecks7.B25
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem roots100 : run (SixEval.check) 100 1 = true := by decide +kernel
private theorem roots101 : run (SixEval.check) 101 1 = true := by decide +kernel
private theorem roots102 : run (SixEval.check) 102 1 = true := by decide +kernel
private theorem roots103 : run (SixEval.check) 103 1 = true := by decide +kernel
theorem roots : Span (SixEval.check) 100 104 := (join (join (sound roots100) (sound roots101)) (join (sound roots102) (sound roots103)))
end TuranK4Minus.SixChecks7.B25
