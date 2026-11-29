import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B218
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts6976 : run (FastHost.check) 6976 4 = true := by decide +kernel
private theorem hosts6980 : run (FastHost.check) 6980 4 = true := by decide +kernel
private theorem hosts6984 : run (FastHost.check) 6984 4 = true := by decide +kernel
private theorem hosts6988 : run (FastHost.check) 6988 4 = true := by decide +kernel
private theorem hosts6992 : run (FastHost.check) 6992 4 = true := by decide +kernel
private theorem hosts6996 : run (FastHost.check) 6996 4 = true := by decide +kernel
private theorem hosts7000 : run (FastHost.check) 7000 4 = true := by decide +kernel
private theorem hosts7004 : run (FastHost.check) 7004 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 6976 7008 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts6976) (sound hosts6980)) (join (sound hosts6984) (sound hosts6988))) (join (join (sound hosts6992) (sound hosts6996)) (join (sound hosts7000) (sound hosts7004)))) : Span (FastHost.check) 6976 7008) i lo hi
end TuranK4Minus.ClassChecks7.B218
