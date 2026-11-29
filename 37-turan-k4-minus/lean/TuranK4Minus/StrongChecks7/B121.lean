import TuranK4Minus.StrongHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.StrongChecks7.B121
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts7744 : run (StrongHost.check) 7744 4 = true := by decide +kernel
private theorem hosts7748 : run (StrongHost.check) 7748 4 = true := by decide +kernel
private theorem hosts7752 : run (StrongHost.check) 7752 4 = true := by decide +kernel
private theorem hosts7756 : run (StrongHost.check) 7756 4 = true := by decide +kernel
private theorem hosts7760 : run (StrongHost.check) 7760 4 = true := by decide +kernel
private theorem hosts7764 : run (StrongHost.check) 7764 4 = true := by decide +kernel
private theorem hosts7768 : run (StrongHost.check) 7768 4 = true := by decide +kernel
private theorem hosts7772 : run (StrongHost.check) 7772 4 = true := by decide +kernel
private theorem hosts7776 : run (StrongHost.check) 7776 4 = true := by decide +kernel
private theorem hosts7780 : run (StrongHost.check) 7780 4 = true := by decide +kernel
private theorem hosts7784 : run (StrongHost.check) 7784 4 = true := by decide +kernel
private theorem hosts7788 : run (StrongHost.check) 7788 4 = true := by decide +kernel
private theorem hosts7792 : run (StrongHost.check) 7792 4 = true := by decide +kernel
private theorem hosts7796 : run (StrongHost.check) 7796 4 = true := by decide +kernel
private theorem hosts7800 : run (StrongHost.check) 7800 4 = true := by decide +kernel
private theorem hosts7804 : run (StrongHost.check) 7804 4 = true := by decide +kernel
theorem hosts : Span (StrongHost.check) 7744 7808 := (join (join (join (join (sound hosts7744) (sound hosts7748)) (join (sound hosts7752) (sound hosts7756))) (join (join (sound hosts7760) (sound hosts7764)) (join (sound hosts7768) (sound hosts7772)))) (join (join (join (sound hosts7776) (sound hosts7780)) (join (sound hosts7784) (sound hosts7788))) (join (join (sound hosts7792) (sound hosts7796)) (join (sound hosts7800) (sound hosts7804)))))
end TuranK4Minus.StrongChecks7.B121
