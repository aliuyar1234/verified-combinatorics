import TuranK4Minus.StrongHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.StrongChecks7.B12
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts768 : run (StrongHost.check) 768 4 = true := by decide +kernel
private theorem hosts772 : run (StrongHost.check) 772 4 = true := by decide +kernel
private theorem hosts776 : run (StrongHost.check) 776 4 = true := by decide +kernel
private theorem hosts780 : run (StrongHost.check) 780 4 = true := by decide +kernel
private theorem hosts784 : run (StrongHost.check) 784 4 = true := by decide +kernel
private theorem hosts788 : run (StrongHost.check) 788 4 = true := by decide +kernel
private theorem hosts792 : run (StrongHost.check) 792 4 = true := by decide +kernel
private theorem hosts796 : run (StrongHost.check) 796 4 = true := by decide +kernel
private theorem hosts800 : run (StrongHost.check) 800 4 = true := by decide +kernel
private theorem hosts804 : run (StrongHost.check) 804 4 = true := by decide +kernel
private theorem hosts808 : run (StrongHost.check) 808 4 = true := by decide +kernel
private theorem hosts812 : run (StrongHost.check) 812 4 = true := by decide +kernel
private theorem hosts816 : run (StrongHost.check) 816 4 = true := by decide +kernel
private theorem hosts820 : run (StrongHost.check) 820 4 = true := by decide +kernel
private theorem hosts824 : run (StrongHost.check) 824 4 = true := by decide +kernel
private theorem hosts828 : run (StrongHost.check) 828 4 = true := by decide +kernel
theorem hosts : Span (StrongHost.check) 768 832 := (join (join (join (join (sound hosts768) (sound hosts772)) (join (sound hosts776) (sound hosts780))) (join (join (sound hosts784) (sound hosts788)) (join (sound hosts792) (sound hosts796)))) (join (join (join (sound hosts800) (sound hosts804)) (join (sound hosts808) (sound hosts812))) (join (join (sound hosts816) (sound hosts820)) (join (sound hosts824) (sound hosts828)))))
end TuranK4Minus.StrongChecks7.B12
