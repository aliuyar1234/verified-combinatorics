import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B239
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts7648 : run (FastHost.check) 7648 4 = true := by decide +kernel
private theorem hosts7652 : run (FastHost.check) 7652 4 = true := by decide +kernel
private theorem hosts7656 : run (FastHost.check) 7656 4 = true := by decide +kernel
private theorem hosts7660 : run (FastHost.check) 7660 4 = true := by decide +kernel
private theorem hosts7664 : run (FastHost.check) 7664 4 = true := by decide +kernel
private theorem hosts7668 : run (FastHost.check) 7668 4 = true := by decide +kernel
private theorem hosts7672 : run (FastHost.check) 7672 4 = true := by decide +kernel
private theorem hosts7676 : run (FastHost.check) 7676 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 7648 7680 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts7648) (sound hosts7652)) (join (sound hosts7656) (sound hosts7660))) (join (join (sound hosts7664) (sound hosts7668)) (join (sound hosts7672) (sound hosts7676)))) : Span (FastHost.check) 7648 7680) i lo hi
end TuranK4Minus.ClassChecks7.B239
