import TuranK4Minus.SixEval
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.SixChecks7.B18
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem roots72 : run (SixEval.check) 72 1 = true := by decide +kernel
private theorem roots73 : run (SixEval.check) 73 1 = true := by decide +kernel
private theorem roots74 : run (SixEval.check) 74 1 = true := by decide +kernel
private theorem roots75 : run (SixEval.check) 75 1 = true := by decide +kernel
theorem roots : Span (SixEval.check) 72 76 := (join (join (sound roots72) (sound roots73)) (join (sound roots74) (sound roots75)))
end TuranK4Minus.SixChecks7.B18
