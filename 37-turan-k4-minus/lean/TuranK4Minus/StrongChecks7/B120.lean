import TuranK4Minus.StrongHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.StrongChecks7.B120
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts7680 : run (StrongHost.check) 7680 4 = true := by decide +kernel
private theorem hosts7684 : run (StrongHost.check) 7684 4 = true := by decide +kernel
private theorem hosts7688 : run (StrongHost.check) 7688 4 = true := by decide +kernel
private theorem hosts7692 : run (StrongHost.check) 7692 4 = true := by decide +kernel
private theorem hosts7696 : run (StrongHost.check) 7696 4 = true := by decide +kernel
private theorem hosts7700 : run (StrongHost.check) 7700 4 = true := by decide +kernel
private theorem hosts7704 : run (StrongHost.check) 7704 4 = true := by decide +kernel
private theorem hosts7708 : run (StrongHost.check) 7708 4 = true := by decide +kernel
private theorem hosts7712 : run (StrongHost.check) 7712 4 = true := by decide +kernel
private theorem hosts7716 : run (StrongHost.check) 7716 4 = true := by decide +kernel
private theorem hosts7720 : run (StrongHost.check) 7720 4 = true := by decide +kernel
private theorem hosts7724 : run (StrongHost.check) 7724 4 = true := by decide +kernel
private theorem hosts7728 : run (StrongHost.check) 7728 4 = true := by decide +kernel
private theorem hosts7732 : run (StrongHost.check) 7732 4 = true := by decide +kernel
private theorem hosts7736 : run (StrongHost.check) 7736 4 = true := by decide +kernel
private theorem hosts7740 : run (StrongHost.check) 7740 4 = true := by decide +kernel
theorem hosts : Span (StrongHost.check) 7680 7744 := (join (join (join (join (sound hosts7680) (sound hosts7684)) (join (sound hosts7688) (sound hosts7692))) (join (join (sound hosts7696) (sound hosts7700)) (join (sound hosts7704) (sound hosts7708)))) (join (join (join (sound hosts7712) (sound hosts7716)) (join (sound hosts7720) (sound hosts7724))) (join (join (sound hosts7728) (sound hosts7732)) (join (sound hosts7736) (sound hosts7740)))))
end TuranK4Minus.StrongChecks7.B120
