import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B216
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts6912 : run (FastHost.check) 6912 4 = true := by decide +kernel
private theorem hosts6916 : run (FastHost.check) 6916 4 = true := by decide +kernel
private theorem hosts6920 : run (FastHost.check) 6920 4 = true := by decide +kernel
private theorem hosts6924 : run (FastHost.check) 6924 4 = true := by decide +kernel
private theorem hosts6928 : run (FastHost.check) 6928 4 = true := by decide +kernel
private theorem hosts6932 : run (FastHost.check) 6932 4 = true := by decide +kernel
private theorem hosts6936 : run (FastHost.check) 6936 4 = true := by decide +kernel
private theorem hosts6940 : run (FastHost.check) 6940 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 6912 6944 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts6912) (sound hosts6916)) (join (sound hosts6920) (sound hosts6924))) (join (join (sound hosts6928) (sound hosts6932)) (join (sound hosts6936) (sound hosts6940)))) : Span (FastHost.check) 6912 6944) i lo hi
end TuranK4Minus.ClassChecks7.B216
