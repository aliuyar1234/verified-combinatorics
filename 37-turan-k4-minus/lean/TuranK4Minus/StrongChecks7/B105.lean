import TuranK4Minus.StrongHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.StrongChecks7.B105
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts6720 : run (StrongHost.check) 6720 4 = true := by decide +kernel
private theorem hosts6724 : run (StrongHost.check) 6724 4 = true := by decide +kernel
private theorem hosts6728 : run (StrongHost.check) 6728 4 = true := by decide +kernel
private theorem hosts6732 : run (StrongHost.check) 6732 4 = true := by decide +kernel
private theorem hosts6736 : run (StrongHost.check) 6736 4 = true := by decide +kernel
private theorem hosts6740 : run (StrongHost.check) 6740 4 = true := by decide +kernel
private theorem hosts6744 : run (StrongHost.check) 6744 4 = true := by decide +kernel
private theorem hosts6748 : run (StrongHost.check) 6748 4 = true := by decide +kernel
private theorem hosts6752 : run (StrongHost.check) 6752 4 = true := by decide +kernel
private theorem hosts6756 : run (StrongHost.check) 6756 4 = true := by decide +kernel
private theorem hosts6760 : run (StrongHost.check) 6760 4 = true := by decide +kernel
private theorem hosts6764 : run (StrongHost.check) 6764 4 = true := by decide +kernel
private theorem hosts6768 : run (StrongHost.check) 6768 4 = true := by decide +kernel
private theorem hosts6772 : run (StrongHost.check) 6772 4 = true := by decide +kernel
private theorem hosts6776 : run (StrongHost.check) 6776 4 = true := by decide +kernel
private theorem hosts6780 : run (StrongHost.check) 6780 4 = true := by decide +kernel
theorem hosts : Span (StrongHost.check) 6720 6784 := (join (join (join (join (sound hosts6720) (sound hosts6724)) (join (sound hosts6728) (sound hosts6732))) (join (join (sound hosts6736) (sound hosts6740)) (join (sound hosts6744) (sound hosts6748)))) (join (join (join (sound hosts6752) (sound hosts6756)) (join (sound hosts6760) (sound hosts6764))) (join (join (sound hosts6768) (sound hosts6772)) (join (sound hosts6776) (sound hosts6780)))))
end TuranK4Minus.StrongChecks7.B105
