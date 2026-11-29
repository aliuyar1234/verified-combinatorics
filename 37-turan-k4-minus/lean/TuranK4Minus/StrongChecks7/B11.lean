import TuranK4Minus.StrongHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.StrongChecks7.B11
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts704 : run (StrongHost.check) 704 4 = true := by decide +kernel
private theorem hosts708 : run (StrongHost.check) 708 4 = true := by decide +kernel
private theorem hosts712 : run (StrongHost.check) 712 4 = true := by decide +kernel
private theorem hosts716 : run (StrongHost.check) 716 4 = true := by decide +kernel
private theorem hosts720 : run (StrongHost.check) 720 4 = true := by decide +kernel
private theorem hosts724 : run (StrongHost.check) 724 4 = true := by decide +kernel
private theorem hosts728 : run (StrongHost.check) 728 4 = true := by decide +kernel
private theorem hosts732 : run (StrongHost.check) 732 4 = true := by decide +kernel
private theorem hosts736 : run (StrongHost.check) 736 4 = true := by decide +kernel
private theorem hosts740 : run (StrongHost.check) 740 4 = true := by decide +kernel
private theorem hosts744 : run (StrongHost.check) 744 4 = true := by decide +kernel
private theorem hosts748 : run (StrongHost.check) 748 4 = true := by decide +kernel
private theorem hosts752 : run (StrongHost.check) 752 4 = true := by decide +kernel
private theorem hosts756 : run (StrongHost.check) 756 4 = true := by decide +kernel
private theorem hosts760 : run (StrongHost.check) 760 4 = true := by decide +kernel
private theorem hosts764 : run (StrongHost.check) 764 4 = true := by decide +kernel
theorem hosts : Span (StrongHost.check) 704 768 := (join (join (join (join (sound hosts704) (sound hosts708)) (join (sound hosts712) (sound hosts716))) (join (join (sound hosts720) (sound hosts724)) (join (sound hosts728) (sound hosts732)))) (join (join (join (sound hosts736) (sound hosts740)) (join (sound hosts744) (sound hosts748))) (join (join (sound hosts752) (sound hosts756)) (join (sound hosts760) (sound hosts764)))))
end TuranK4Minus.StrongChecks7.B11
