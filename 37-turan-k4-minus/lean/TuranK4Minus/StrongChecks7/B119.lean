import TuranK4Minus.StrongHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.StrongChecks7.B119
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts7616 : run (StrongHost.check) 7616 4 = true := by decide +kernel
private theorem hosts7620 : run (StrongHost.check) 7620 4 = true := by decide +kernel
private theorem hosts7624 : run (StrongHost.check) 7624 4 = true := by decide +kernel
private theorem hosts7628 : run (StrongHost.check) 7628 4 = true := by decide +kernel
private theorem hosts7632 : run (StrongHost.check) 7632 4 = true := by decide +kernel
private theorem hosts7636 : run (StrongHost.check) 7636 4 = true := by decide +kernel
private theorem hosts7640 : run (StrongHost.check) 7640 4 = true := by decide +kernel
private theorem hosts7644 : run (StrongHost.check) 7644 4 = true := by decide +kernel
private theorem hosts7648 : run (StrongHost.check) 7648 4 = true := by decide +kernel
private theorem hosts7652 : run (StrongHost.check) 7652 4 = true := by decide +kernel
private theorem hosts7656 : run (StrongHost.check) 7656 4 = true := by decide +kernel
private theorem hosts7660 : run (StrongHost.check) 7660 4 = true := by decide +kernel
private theorem hosts7664 : run (StrongHost.check) 7664 4 = true := by decide +kernel
private theorem hosts7668 : run (StrongHost.check) 7668 4 = true := by decide +kernel
private theorem hosts7672 : run (StrongHost.check) 7672 4 = true := by decide +kernel
private theorem hosts7676 : run (StrongHost.check) 7676 4 = true := by decide +kernel
theorem hosts : Span (StrongHost.check) 7616 7680 := (join (join (join (join (sound hosts7616) (sound hosts7620)) (join (sound hosts7624) (sound hosts7628))) (join (join (sound hosts7632) (sound hosts7636)) (join (sound hosts7640) (sound hosts7644)))) (join (join (join (sound hosts7648) (sound hosts7652)) (join (sound hosts7656) (sound hosts7660))) (join (join (sound hosts7664) (sound hosts7668)) (join (sound hosts7672) (sound hosts7676)))))
end TuranK4Minus.StrongChecks7.B119
