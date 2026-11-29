import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B192
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts6144 : run (FastHost.check) 6144 4 = true := by decide +kernel
private theorem hosts6148 : run (FastHost.check) 6148 4 = true := by decide +kernel
private theorem hosts6152 : run (FastHost.check) 6152 4 = true := by decide +kernel
private theorem hosts6156 : run (FastHost.check) 6156 4 = true := by decide +kernel
private theorem hosts6160 : run (FastHost.check) 6160 4 = true := by decide +kernel
private theorem hosts6164 : run (FastHost.check) 6164 4 = true := by decide +kernel
private theorem hosts6168 : run (FastHost.check) 6168 4 = true := by decide +kernel
private theorem hosts6172 : run (FastHost.check) 6172 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 6144 6176 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts6144) (sound hosts6148)) (join (sound hosts6152) (sound hosts6156))) (join (join (sound hosts6160) (sound hosts6164)) (join (sound hosts6168) (sound hosts6172)))) : Span (FastHost.check) 6144 6176) i lo hi
end TuranK4Minus.ClassChecks7.B192
