import TuranK4Minus.SixEval
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.SixChecks7.B23
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem roots92 : run (SixEval.check) 92 1 = true := by decide +kernel
private theorem roots93 : run (SixEval.check) 93 1 = true := by decide +kernel
private theorem roots94 : run (SixEval.check) 94 1 = true := by decide +kernel
private theorem roots95 : run (SixEval.check) 95 1 = true := by decide +kernel
theorem roots : Span (SixEval.check) 92 96 := (join (join (sound roots92) (sound roots93)) (join (sound roots94) (sound roots95)))
end TuranK4Minus.SixChecks7.B23
