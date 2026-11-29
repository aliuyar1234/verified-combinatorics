import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B147
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts4704 : run (FastHost.check) 4704 4 = true := by decide +kernel
private theorem hosts4708 : run (FastHost.check) 4708 4 = true := by decide +kernel
private theorem hosts4712 : run (FastHost.check) 4712 4 = true := by decide +kernel
private theorem hosts4716 : run (FastHost.check) 4716 4 = true := by decide +kernel
private theorem hosts4720 : run (FastHost.check) 4720 4 = true := by decide +kernel
private theorem hosts4724 : run (FastHost.check) 4724 4 = true := by decide +kernel
private theorem hosts4728 : run (FastHost.check) 4728 4 = true := by decide +kernel
private theorem hosts4732 : run (FastHost.check) 4732 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 4704 4736 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts4704) (sound hosts4708)) (join (sound hosts4712) (sound hosts4716))) (join (join (sound hosts4720) (sound hosts4724)) (join (sound hosts4728) (sound hosts4732)))) : Span (FastHost.check) 4704 4736) i lo hi
end TuranK4Minus.ClassChecks7.B147
