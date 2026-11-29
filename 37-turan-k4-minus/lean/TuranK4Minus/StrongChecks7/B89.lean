import TuranK4Minus.StrongHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.StrongChecks7.B89
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts5696 : run (StrongHost.check) 5696 4 = true := by decide +kernel
private theorem hosts5700 : run (StrongHost.check) 5700 4 = true := by decide +kernel
private theorem hosts5704 : run (StrongHost.check) 5704 4 = true := by decide +kernel
private theorem hosts5708 : run (StrongHost.check) 5708 4 = true := by decide +kernel
private theorem hosts5712 : run (StrongHost.check) 5712 4 = true := by decide +kernel
private theorem hosts5716 : run (StrongHost.check) 5716 4 = true := by decide +kernel
private theorem hosts5720 : run (StrongHost.check) 5720 4 = true := by decide +kernel
private theorem hosts5724 : run (StrongHost.check) 5724 4 = true := by decide +kernel
private theorem hosts5728 : run (StrongHost.check) 5728 4 = true := by decide +kernel
private theorem hosts5732 : run (StrongHost.check) 5732 4 = true := by decide +kernel
private theorem hosts5736 : run (StrongHost.check) 5736 4 = true := by decide +kernel
private theorem hosts5740 : run (StrongHost.check) 5740 4 = true := by decide +kernel
private theorem hosts5744 : run (StrongHost.check) 5744 4 = true := by decide +kernel
private theorem hosts5748 : run (StrongHost.check) 5748 4 = true := by decide +kernel
private theorem hosts5752 : run (StrongHost.check) 5752 4 = true := by decide +kernel
private theorem hosts5756 : run (StrongHost.check) 5756 4 = true := by decide +kernel
theorem hosts : Span (StrongHost.check) 5696 5760 := (join (join (join (join (sound hosts5696) (sound hosts5700)) (join (sound hosts5704) (sound hosts5708))) (join (join (sound hosts5712) (sound hosts5716)) (join (sound hosts5720) (sound hosts5724)))) (join (join (join (sound hosts5728) (sound hosts5732)) (join (sound hosts5736) (sound hosts5740))) (join (join (sound hosts5744) (sound hosts5748)) (join (sound hosts5752) (sound hosts5756)))))
end TuranK4Minus.StrongChecks7.B89
