import TuranK4Minus.SixEval
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.SixChecks7.B0
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem roots0 : run (SixEval.check) 0 1 = true := by decide +kernel
private theorem roots1 : run (SixEval.check) 1 1 = true := by decide +kernel
private theorem roots2 : run (SixEval.check) 2 1 = true := by decide +kernel
private theorem roots3 : run (SixEval.check) 3 1 = true := by decide +kernel
theorem roots : Span (SixEval.check) 0 4 := (join (join (sound roots0) (sound roots1)) (join (sound roots2) (sound roots3)))
end TuranK4Minus.SixChecks7.B0
