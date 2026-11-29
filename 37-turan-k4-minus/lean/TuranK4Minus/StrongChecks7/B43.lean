import TuranK4Minus.StrongHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.StrongChecks7.B43
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts2752 : run (StrongHost.check) 2752 4 = true := by decide +kernel
private theorem hosts2756 : run (StrongHost.check) 2756 4 = true := by decide +kernel
private theorem hosts2760 : run (StrongHost.check) 2760 4 = true := by decide +kernel
private theorem hosts2764 : run (StrongHost.check) 2764 4 = true := by decide +kernel
private theorem hosts2768 : run (StrongHost.check) 2768 4 = true := by decide +kernel
private theorem hosts2772 : run (StrongHost.check) 2772 4 = true := by decide +kernel
private theorem hosts2776 : run (StrongHost.check) 2776 4 = true := by decide +kernel
private theorem hosts2780 : run (StrongHost.check) 2780 4 = true := by decide +kernel
private theorem hosts2784 : run (StrongHost.check) 2784 4 = true := by decide +kernel
private theorem hosts2788 : run (StrongHost.check) 2788 4 = true := by decide +kernel
private theorem hosts2792 : run (StrongHost.check) 2792 4 = true := by decide +kernel
private theorem hosts2796 : run (StrongHost.check) 2796 4 = true := by decide +kernel
private theorem hosts2800 : run (StrongHost.check) 2800 4 = true := by decide +kernel
private theorem hosts2804 : run (StrongHost.check) 2804 4 = true := by decide +kernel
private theorem hosts2808 : run (StrongHost.check) 2808 4 = true := by decide +kernel
private theorem hosts2812 : run (StrongHost.check) 2812 4 = true := by decide +kernel
theorem hosts : Span (StrongHost.check) 2752 2816 := (join (join (join (join (sound hosts2752) (sound hosts2756)) (join (sound hosts2760) (sound hosts2764))) (join (join (sound hosts2768) (sound hosts2772)) (join (sound hosts2776) (sound hosts2780)))) (join (join (join (sound hosts2784) (sound hosts2788)) (join (sound hosts2792) (sound hosts2796))) (join (join (sound hosts2800) (sound hosts2804)) (join (sound hosts2808) (sound hosts2812)))))
end TuranK4Minus.StrongChecks7.B43
