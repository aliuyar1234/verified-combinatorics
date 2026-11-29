import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B219
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts7008 : run (FastHost.check) 7008 4 = true := by decide +kernel
private theorem hosts7012 : run (FastHost.check) 7012 4 = true := by decide +kernel
private theorem hosts7016 : run (FastHost.check) 7016 4 = true := by decide +kernel
private theorem hosts7020 : run (FastHost.check) 7020 4 = true := by decide +kernel
private theorem hosts7024 : run (FastHost.check) 7024 4 = true := by decide +kernel
private theorem hosts7028 : run (FastHost.check) 7028 4 = true := by decide +kernel
private theorem hosts7032 : run (FastHost.check) 7032 4 = true := by decide +kernel
private theorem hosts7036 : run (FastHost.check) 7036 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 7008 7040 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts7008) (sound hosts7012)) (join (sound hosts7016) (sound hosts7020))) (join (join (sound hosts7024) (sound hosts7028)) (join (sound hosts7032) (sound hosts7036)))) : Span (FastHost.check) 7008 7040) i lo hi
end TuranK4Minus.ClassChecks7.B219
