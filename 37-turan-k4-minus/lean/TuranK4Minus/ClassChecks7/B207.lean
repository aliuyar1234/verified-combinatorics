import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B207
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts6624 : run (FastHost.check) 6624 4 = true := by decide +kernel
private theorem hosts6628 : run (FastHost.check) 6628 4 = true := by decide +kernel
private theorem hosts6632 : run (FastHost.check) 6632 4 = true := by decide +kernel
private theorem hosts6636 : run (FastHost.check) 6636 4 = true := by decide +kernel
private theorem hosts6640 : run (FastHost.check) 6640 4 = true := by decide +kernel
private theorem hosts6644 : run (FastHost.check) 6644 4 = true := by decide +kernel
private theorem hosts6648 : run (FastHost.check) 6648 4 = true := by decide +kernel
private theorem hosts6652 : run (FastHost.check) 6652 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 6624 6656 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts6624) (sound hosts6628)) (join (sound hosts6632) (sound hosts6636))) (join (join (sound hosts6640) (sound hosts6644)) (join (sound hosts6648) (sound hosts6652)))) : Span (FastHost.check) 6624 6656) i lo hi
end TuranK4Minus.ClassChecks7.B207
