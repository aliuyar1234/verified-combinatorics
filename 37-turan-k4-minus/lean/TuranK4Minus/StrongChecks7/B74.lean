import TuranK4Minus.StrongHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.StrongChecks7.B74
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts4736 : run (StrongHost.check) 4736 4 = true := by decide +kernel
private theorem hosts4740 : run (StrongHost.check) 4740 4 = true := by decide +kernel
private theorem hosts4744 : run (StrongHost.check) 4744 4 = true := by decide +kernel
private theorem hosts4748 : run (StrongHost.check) 4748 4 = true := by decide +kernel
private theorem hosts4752 : run (StrongHost.check) 4752 4 = true := by decide +kernel
private theorem hosts4756 : run (StrongHost.check) 4756 4 = true := by decide +kernel
private theorem hosts4760 : run (StrongHost.check) 4760 4 = true := by decide +kernel
private theorem hosts4764 : run (StrongHost.check) 4764 4 = true := by decide +kernel
private theorem hosts4768 : run (StrongHost.check) 4768 4 = true := by decide +kernel
private theorem hosts4772 : run (StrongHost.check) 4772 4 = true := by decide +kernel
private theorem hosts4776 : run (StrongHost.check) 4776 4 = true := by decide +kernel
private theorem hosts4780 : run (StrongHost.check) 4780 4 = true := by decide +kernel
private theorem hosts4784 : run (StrongHost.check) 4784 4 = true := by decide +kernel
private theorem hosts4788 : run (StrongHost.check) 4788 4 = true := by decide +kernel
private theorem hosts4792 : run (StrongHost.check) 4792 4 = true := by decide +kernel
private theorem hosts4796 : run (StrongHost.check) 4796 4 = true := by decide +kernel
theorem hosts : Span (StrongHost.check) 4736 4800 := (join (join (join (join (sound hosts4736) (sound hosts4740)) (join (sound hosts4744) (sound hosts4748))) (join (join (sound hosts4752) (sound hosts4756)) (join (sound hosts4760) (sound hosts4764)))) (join (join (join (sound hosts4768) (sound hosts4772)) (join (sound hosts4776) (sound hosts4780))) (join (join (sound hosts4784) (sound hosts4788)) (join (sound hosts4792) (sound hosts4796)))))
end TuranK4Minus.StrongChecks7.B74
