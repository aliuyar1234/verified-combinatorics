import TuranK4Minus.SixEval
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.SixChecks7.B16
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem roots64 : run (SixEval.check) 64 1 = true := by decide +kernel
private theorem roots65 : run (SixEval.check) 65 1 = true := by decide +kernel
private theorem roots66 : run (SixEval.check) 66 1 = true := by decide +kernel
private theorem roots67 : run (SixEval.check) 67 1 = true := by decide +kernel
theorem roots : Span (SixEval.check) 64 68 := (join (join (sound roots64) (sound roots65)) (join (sound roots66) (sound roots67)))
end TuranK4Minus.SixChecks7.B16
