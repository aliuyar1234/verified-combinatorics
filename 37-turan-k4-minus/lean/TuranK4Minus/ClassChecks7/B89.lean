import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B89
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts2848 : run (FastHost.check) 2848 4 = true := by decide +kernel
private theorem hosts2852 : run (FastHost.check) 2852 4 = true := by decide +kernel
private theorem hosts2856 : run (FastHost.check) 2856 4 = true := by decide +kernel
private theorem hosts2860 : run (FastHost.check) 2860 4 = true := by decide +kernel
private theorem hosts2864 : run (FastHost.check) 2864 4 = true := by decide +kernel
private theorem hosts2868 : run (FastHost.check) 2868 4 = true := by decide +kernel
private theorem hosts2872 : run (FastHost.check) 2872 4 = true := by decide +kernel
private theorem hosts2876 : run (FastHost.check) 2876 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 2848 2880 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts2848) (sound hosts2852)) (join (sound hosts2856) (sound hosts2860))) (join (join (sound hosts2864) (sound hosts2868)) (join (sound hosts2872) (sound hosts2876)))) : Span (FastHost.check) 2848 2880) i lo hi
end TuranK4Minus.ClassChecks7.B89
