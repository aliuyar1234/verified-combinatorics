import TuranK4Minus.SixEval
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.SixChecks7.B6
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem roots24 : run (SixEval.check) 24 1 = true := by decide +kernel
private theorem roots25 : run (SixEval.check) 25 1 = true := by decide +kernel
private theorem roots26 : run (SixEval.check) 26 1 = true := by decide +kernel
private theorem roots27 : run (SixEval.check) 27 1 = true := by decide +kernel
theorem roots : Span (SixEval.check) 24 28 := (join (join (sound roots24) (sound roots25)) (join (sound roots26) (sound roots27)))
end TuranK4Minus.SixChecks7.B6
