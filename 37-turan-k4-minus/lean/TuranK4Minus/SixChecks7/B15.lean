import TuranK4Minus.SixEval
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.SixChecks7.B15
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem roots60 : run (SixEval.check) 60 1 = true := by decide +kernel
private theorem roots61 : run (SixEval.check) 61 1 = true := by decide +kernel
private theorem roots62 : run (SixEval.check) 62 1 = true := by decide +kernel
private theorem roots63 : run (SixEval.check) 63 1 = true := by decide +kernel
theorem roots : Span (SixEval.check) 60 64 := (join (join (sound roots60) (sound roots61)) (join (sound roots62) (sound roots63)))
end TuranK4Minus.SixChecks7.B15
