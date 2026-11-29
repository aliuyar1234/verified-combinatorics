import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B144
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts4608 : run (FastHost.check) 4608 4 = true := by decide +kernel
private theorem hosts4612 : run (FastHost.check) 4612 4 = true := by decide +kernel
private theorem hosts4616 : run (FastHost.check) 4616 4 = true := by decide +kernel
private theorem hosts4620 : run (FastHost.check) 4620 4 = true := by decide +kernel
private theorem hosts4624 : run (FastHost.check) 4624 4 = true := by decide +kernel
private theorem hosts4628 : run (FastHost.check) 4628 4 = true := by decide +kernel
private theorem hosts4632 : run (FastHost.check) 4632 4 = true := by decide +kernel
private theorem hosts4636 : run (FastHost.check) 4636 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 4608 4640 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts4608) (sound hosts4612)) (join (sound hosts4616) (sound hosts4620))) (join (join (sound hosts4624) (sound hosts4628)) (join (sound hosts4632) (sound hosts4636)))) : Span (FastHost.check) 4608 4640) i lo hi
end TuranK4Minus.ClassChecks7.B144
