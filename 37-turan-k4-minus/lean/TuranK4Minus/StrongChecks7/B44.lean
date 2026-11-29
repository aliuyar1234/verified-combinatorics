import TuranK4Minus.StrongHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.StrongChecks7.B44
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts2816 : run (StrongHost.check) 2816 4 = true := by decide +kernel
private theorem hosts2820 : run (StrongHost.check) 2820 4 = true := by decide +kernel
private theorem hosts2824 : run (StrongHost.check) 2824 4 = true := by decide +kernel
private theorem hosts2828 : run (StrongHost.check) 2828 4 = true := by decide +kernel
private theorem hosts2832 : run (StrongHost.check) 2832 4 = true := by decide +kernel
private theorem hosts2836 : run (StrongHost.check) 2836 4 = true := by decide +kernel
private theorem hosts2840 : run (StrongHost.check) 2840 4 = true := by decide +kernel
private theorem hosts2844 : run (StrongHost.check) 2844 4 = true := by decide +kernel
private theorem hosts2848 : run (StrongHost.check) 2848 4 = true := by decide +kernel
private theorem hosts2852 : run (StrongHost.check) 2852 4 = true := by decide +kernel
private theorem hosts2856 : run (StrongHost.check) 2856 4 = true := by decide +kernel
private theorem hosts2860 : run (StrongHost.check) 2860 4 = true := by decide +kernel
private theorem hosts2864 : run (StrongHost.check) 2864 4 = true := by decide +kernel
private theorem hosts2868 : run (StrongHost.check) 2868 4 = true := by decide +kernel
private theorem hosts2872 : run (StrongHost.check) 2872 4 = true := by decide +kernel
private theorem hosts2876 : run (StrongHost.check) 2876 4 = true := by decide +kernel
theorem hosts : Span (StrongHost.check) 2816 2880 := (join (join (join (join (sound hosts2816) (sound hosts2820)) (join (sound hosts2824) (sound hosts2828))) (join (join (sound hosts2832) (sound hosts2836)) (join (sound hosts2840) (sound hosts2844)))) (join (join (join (sound hosts2848) (sound hosts2852)) (join (sound hosts2856) (sound hosts2860))) (join (join (sound hosts2864) (sound hosts2868)) (join (sound hosts2872) (sound hosts2876)))))
end TuranK4Minus.StrongChecks7.B44
