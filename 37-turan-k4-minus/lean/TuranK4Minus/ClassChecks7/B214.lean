import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B214
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts6848 : run (FastHost.check) 6848 4 = true := by decide +kernel
private theorem hosts6852 : run (FastHost.check) 6852 4 = true := by decide +kernel
private theorem hosts6856 : run (FastHost.check) 6856 4 = true := by decide +kernel
private theorem hosts6860 : run (FastHost.check) 6860 4 = true := by decide +kernel
private theorem hosts6864 : run (FastHost.check) 6864 4 = true := by decide +kernel
private theorem hosts6868 : run (FastHost.check) 6868 4 = true := by decide +kernel
private theorem hosts6872 : run (FastHost.check) 6872 4 = true := by decide +kernel
private theorem hosts6876 : run (FastHost.check) 6876 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 6848 6880 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts6848) (sound hosts6852)) (join (sound hosts6856) (sound hosts6860))) (join (join (sound hosts6864) (sound hosts6868)) (join (sound hosts6872) (sound hosts6876)))) : Span (FastHost.check) 6848 6880) i lo hi
end TuranK4Minus.ClassChecks7.B214
