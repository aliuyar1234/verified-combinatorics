import TuranK4Minus.StrongHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.StrongChecks7.B13
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts832 : run (StrongHost.check) 832 4 = true := by decide +kernel
private theorem hosts836 : run (StrongHost.check) 836 4 = true := by decide +kernel
private theorem hosts840 : run (StrongHost.check) 840 4 = true := by decide +kernel
private theorem hosts844 : run (StrongHost.check) 844 4 = true := by decide +kernel
private theorem hosts848 : run (StrongHost.check) 848 4 = true := by decide +kernel
private theorem hosts852 : run (StrongHost.check) 852 4 = true := by decide +kernel
private theorem hosts856 : run (StrongHost.check) 856 4 = true := by decide +kernel
private theorem hosts860 : run (StrongHost.check) 860 4 = true := by decide +kernel
private theorem hosts864 : run (StrongHost.check) 864 4 = true := by decide +kernel
private theorem hosts868 : run (StrongHost.check) 868 4 = true := by decide +kernel
private theorem hosts872 : run (StrongHost.check) 872 4 = true := by decide +kernel
private theorem hosts876 : run (StrongHost.check) 876 4 = true := by decide +kernel
private theorem hosts880 : run (StrongHost.check) 880 4 = true := by decide +kernel
private theorem hosts884 : run (StrongHost.check) 884 4 = true := by decide +kernel
private theorem hosts888 : run (StrongHost.check) 888 4 = true := by decide +kernel
private theorem hosts892 : run (StrongHost.check) 892 4 = true := by decide +kernel
theorem hosts : Span (StrongHost.check) 832 896 := (join (join (join (join (sound hosts832) (sound hosts836)) (join (sound hosts840) (sound hosts844))) (join (join (sound hosts848) (sound hosts852)) (join (sound hosts856) (sound hosts860)))) (join (join (join (sound hosts864) (sound hosts868)) (join (sound hosts872) (sound hosts876))) (join (join (sound hosts880) (sound hosts884)) (join (sound hosts888) (sound hosts892)))))
end TuranK4Minus.StrongChecks7.B13
