import TuranK4Minus.StrongHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.StrongChecks7.B90
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts5760 : run (StrongHost.check) 5760 4 = true := by decide +kernel
private theorem hosts5764 : run (StrongHost.check) 5764 4 = true := by decide +kernel
private theorem hosts5768 : run (StrongHost.check) 5768 4 = true := by decide +kernel
private theorem hosts5772 : run (StrongHost.check) 5772 4 = true := by decide +kernel
private theorem hosts5776 : run (StrongHost.check) 5776 4 = true := by decide +kernel
private theorem hosts5780 : run (StrongHost.check) 5780 4 = true := by decide +kernel
private theorem hosts5784 : run (StrongHost.check) 5784 4 = true := by decide +kernel
private theorem hosts5788 : run (StrongHost.check) 5788 4 = true := by decide +kernel
private theorem hosts5792 : run (StrongHost.check) 5792 4 = true := by decide +kernel
private theorem hosts5796 : run (StrongHost.check) 5796 4 = true := by decide +kernel
private theorem hosts5800 : run (StrongHost.check) 5800 4 = true := by decide +kernel
private theorem hosts5804 : run (StrongHost.check) 5804 4 = true := by decide +kernel
private theorem hosts5808 : run (StrongHost.check) 5808 4 = true := by decide +kernel
private theorem hosts5812 : run (StrongHost.check) 5812 4 = true := by decide +kernel
private theorem hosts5816 : run (StrongHost.check) 5816 4 = true := by decide +kernel
private theorem hosts5820 : run (StrongHost.check) 5820 4 = true := by decide +kernel
theorem hosts : Span (StrongHost.check) 5760 5824 := (join (join (join (join (sound hosts5760) (sound hosts5764)) (join (sound hosts5768) (sound hosts5772))) (join (join (sound hosts5776) (sound hosts5780)) (join (sound hosts5784) (sound hosts5788)))) (join (join (join (sound hosts5792) (sound hosts5796)) (join (sound hosts5800) (sound hosts5804))) (join (join (sound hosts5808) (sound hosts5812)) (join (sound hosts5816) (sound hosts5820)))))
end TuranK4Minus.StrongChecks7.B90
