import TuranK4Minus.SixEval
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.SixChecks7.B19
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem roots76 : run (SixEval.check) 76 1 = true := by decide +kernel
private theorem roots77 : run (SixEval.check) 77 1 = true := by decide +kernel
private theorem roots78 : run (SixEval.check) 78 1 = true := by decide +kernel
private theorem roots79 : run (SixEval.check) 79 1 = true := by decide +kernel
theorem roots : Span (SixEval.check) 76 80 := (join (join (sound roots76) (sound roots77)) (join (sound roots78) (sound roots79)))
end TuranK4Minus.SixChecks7.B19
