import TuranK4Minus.SixEval
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.SixChecks7.B20
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem roots80 : run (SixEval.check) 80 1 = true := by decide +kernel
private theorem roots81 : run (SixEval.check) 81 1 = true := by decide +kernel
private theorem roots82 : run (SixEval.check) 82 1 = true := by decide +kernel
private theorem roots83 : run (SixEval.check) 83 1 = true := by decide +kernel
theorem roots : Span (SixEval.check) 80 84 := (join (join (sound roots80) (sound roots81)) (join (sound roots82) (sound roots83)))
end TuranK4Minus.SixChecks7.B20
