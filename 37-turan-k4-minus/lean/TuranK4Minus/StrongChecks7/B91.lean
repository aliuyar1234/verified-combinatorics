import TuranK4Minus.StrongHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.StrongChecks7.B91
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts5824 : run (StrongHost.check) 5824 4 = true := by decide +kernel
private theorem hosts5828 : run (StrongHost.check) 5828 4 = true := by decide +kernel
private theorem hosts5832 : run (StrongHost.check) 5832 4 = true := by decide +kernel
private theorem hosts5836 : run (StrongHost.check) 5836 4 = true := by decide +kernel
private theorem hosts5840 : run (StrongHost.check) 5840 4 = true := by decide +kernel
private theorem hosts5844 : run (StrongHost.check) 5844 4 = true := by decide +kernel
private theorem hosts5848 : run (StrongHost.check) 5848 4 = true := by decide +kernel
private theorem hosts5852 : run (StrongHost.check) 5852 4 = true := by decide +kernel
private theorem hosts5856 : run (StrongHost.check) 5856 4 = true := by decide +kernel
private theorem hosts5860 : run (StrongHost.check) 5860 4 = true := by decide +kernel
private theorem hosts5864 : run (StrongHost.check) 5864 4 = true := by decide +kernel
private theorem hosts5868 : run (StrongHost.check) 5868 4 = true := by decide +kernel
private theorem hosts5872 : run (StrongHost.check) 5872 4 = true := by decide +kernel
private theorem hosts5876 : run (StrongHost.check) 5876 4 = true := by decide +kernel
private theorem hosts5880 : run (StrongHost.check) 5880 4 = true := by decide +kernel
private theorem hosts5884 : run (StrongHost.check) 5884 4 = true := by decide +kernel
theorem hosts : Span (StrongHost.check) 5824 5888 := (join (join (join (join (sound hosts5824) (sound hosts5828)) (join (sound hosts5832) (sound hosts5836))) (join (join (sound hosts5840) (sound hosts5844)) (join (sound hosts5848) (sound hosts5852)))) (join (join (join (sound hosts5856) (sound hosts5860)) (join (sound hosts5864) (sound hosts5868))) (join (join (sound hosts5872) (sound hosts5876)) (join (sound hosts5880) (sound hosts5884)))))
end TuranK4Minus.StrongChecks7.B91
