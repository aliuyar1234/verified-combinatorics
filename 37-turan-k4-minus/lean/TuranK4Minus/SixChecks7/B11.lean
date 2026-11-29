import TuranK4Minus.SixEval
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.SixChecks7.B11
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem roots44 : run (SixEval.check) 44 1 = true := by decide +kernel
private theorem roots45 : run (SixEval.check) 45 1 = true := by decide +kernel
private theorem roots46 : run (SixEval.check) 46 1 = true := by decide +kernel
private theorem roots47 : run (SixEval.check) 47 1 = true := by decide +kernel
theorem roots : Span (SixEval.check) 44 48 := (join (join (sound roots44) (sound roots45)) (join (sound roots46) (sound roots47)))
end TuranK4Minus.SixChecks7.B11
