import TuranK4Minus.StrongHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.StrongChecks7.B73
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts4672 : run (StrongHost.check) 4672 4 = true := by decide +kernel
private theorem hosts4676 : run (StrongHost.check) 4676 4 = true := by decide +kernel
private theorem hosts4680 : run (StrongHost.check) 4680 4 = true := by decide +kernel
private theorem hosts4684 : run (StrongHost.check) 4684 4 = true := by decide +kernel
private theorem hosts4688 : run (StrongHost.check) 4688 4 = true := by decide +kernel
private theorem hosts4692 : run (StrongHost.check) 4692 4 = true := by decide +kernel
private theorem hosts4696 : run (StrongHost.check) 4696 4 = true := by decide +kernel
private theorem hosts4700 : run (StrongHost.check) 4700 4 = true := by decide +kernel
private theorem hosts4704 : run (StrongHost.check) 4704 4 = true := by decide +kernel
private theorem hosts4708 : run (StrongHost.check) 4708 4 = true := by decide +kernel
private theorem hosts4712 : run (StrongHost.check) 4712 4 = true := by decide +kernel
private theorem hosts4716 : run (StrongHost.check) 4716 4 = true := by decide +kernel
private theorem hosts4720 : run (StrongHost.check) 4720 4 = true := by decide +kernel
private theorem hosts4724 : run (StrongHost.check) 4724 4 = true := by decide +kernel
private theorem hosts4728 : run (StrongHost.check) 4728 4 = true := by decide +kernel
private theorem hosts4732 : run (StrongHost.check) 4732 4 = true := by decide +kernel
theorem hosts : Span (StrongHost.check) 4672 4736 := (join (join (join (join (sound hosts4672) (sound hosts4676)) (join (sound hosts4680) (sound hosts4684))) (join (join (sound hosts4688) (sound hosts4692)) (join (sound hosts4696) (sound hosts4700)))) (join (join (join (sound hosts4704) (sound hosts4708)) (join (sound hosts4712) (sound hosts4716))) (join (join (sound hosts4720) (sound hosts4724)) (join (sound hosts4728) (sound hosts4732)))))
end TuranK4Minus.StrongChecks7.B73
