import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B88
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts2816 : run (FastHost.check) 2816 4 = true := by decide +kernel
private theorem hosts2820 : run (FastHost.check) 2820 4 = true := by decide +kernel
private theorem hosts2824 : run (FastHost.check) 2824 4 = true := by decide +kernel
private theorem hosts2828 : run (FastHost.check) 2828 4 = true := by decide +kernel
private theorem hosts2832 : run (FastHost.check) 2832 4 = true := by decide +kernel
private theorem hosts2836 : run (FastHost.check) 2836 4 = true := by decide +kernel
private theorem hosts2840 : run (FastHost.check) 2840 4 = true := by decide +kernel
private theorem hosts2844 : run (FastHost.check) 2844 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 2816 2848 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts2816) (sound hosts2820)) (join (sound hosts2824) (sound hosts2828))) (join (join (sound hosts2832) (sound hosts2836)) (join (sound hosts2840) (sound hosts2844)))) : Span (FastHost.check) 2816 2848) i lo hi
end TuranK4Minus.ClassChecks7.B88
