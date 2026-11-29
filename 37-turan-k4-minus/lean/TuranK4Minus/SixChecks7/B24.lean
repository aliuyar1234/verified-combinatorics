import TuranK4Minus.SixEval
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.SixChecks7.B24
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem roots96 : run (SixEval.check) 96 1 = true := by decide +kernel
private theorem roots97 : run (SixEval.check) 97 1 = true := by decide +kernel
private theorem roots98 : run (SixEval.check) 98 1 = true := by decide +kernel
private theorem roots99 : run (SixEval.check) 99 1 = true := by decide +kernel
theorem roots : Span (SixEval.check) 96 100 := (join (join (sound roots96) (sound roots97)) (join (sound roots98) (sound roots99)))
end TuranK4Minus.SixChecks7.B24
