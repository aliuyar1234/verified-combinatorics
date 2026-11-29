import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B86
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts2752 : run (FastHost.check) 2752 4 = true := by decide +kernel
private theorem hosts2756 : run (FastHost.check) 2756 4 = true := by decide +kernel
private theorem hosts2760 : run (FastHost.check) 2760 4 = true := by decide +kernel
private theorem hosts2764 : run (FastHost.check) 2764 4 = true := by decide +kernel
private theorem hosts2768 : run (FastHost.check) 2768 4 = true := by decide +kernel
private theorem hosts2772 : run (FastHost.check) 2772 4 = true := by decide +kernel
private theorem hosts2776 : run (FastHost.check) 2776 4 = true := by decide +kernel
private theorem hosts2780 : run (FastHost.check) 2780 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 2752 2784 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts2752) (sound hosts2756)) (join (sound hosts2760) (sound hosts2764))) (join (join (sound hosts2768) (sound hosts2772)) (join (sound hosts2776) (sound hosts2780)))) : Span (FastHost.check) 2752 2784) i lo hi
end TuranK4Minus.ClassChecks7.B86
