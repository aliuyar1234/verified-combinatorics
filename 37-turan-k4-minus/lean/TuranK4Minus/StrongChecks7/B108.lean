import TuranK4Minus.StrongHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.StrongChecks7.B108
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts6912 : run (StrongHost.check) 6912 4 = true := by decide +kernel
private theorem hosts6916 : run (StrongHost.check) 6916 4 = true := by decide +kernel
private theorem hosts6920 : run (StrongHost.check) 6920 4 = true := by decide +kernel
private theorem hosts6924 : run (StrongHost.check) 6924 4 = true := by decide +kernel
private theorem hosts6928 : run (StrongHost.check) 6928 4 = true := by decide +kernel
private theorem hosts6932 : run (StrongHost.check) 6932 4 = true := by decide +kernel
private theorem hosts6936 : run (StrongHost.check) 6936 4 = true := by decide +kernel
private theorem hosts6940 : run (StrongHost.check) 6940 4 = true := by decide +kernel
private theorem hosts6944 : run (StrongHost.check) 6944 4 = true := by decide +kernel
private theorem hosts6948 : run (StrongHost.check) 6948 4 = true := by decide +kernel
private theorem hosts6952 : run (StrongHost.check) 6952 4 = true := by decide +kernel
private theorem hosts6956 : run (StrongHost.check) 6956 4 = true := by decide +kernel
private theorem hosts6960 : run (StrongHost.check) 6960 4 = true := by decide +kernel
private theorem hosts6964 : run (StrongHost.check) 6964 4 = true := by decide +kernel
private theorem hosts6968 : run (StrongHost.check) 6968 4 = true := by decide +kernel
private theorem hosts6972 : run (StrongHost.check) 6972 4 = true := by decide +kernel
theorem hosts : Span (StrongHost.check) 6912 6976 := (join (join (join (join (sound hosts6912) (sound hosts6916)) (join (sound hosts6920) (sound hosts6924))) (join (join (sound hosts6928) (sound hosts6932)) (join (sound hosts6936) (sound hosts6940)))) (join (join (join (sound hosts6944) (sound hosts6948)) (join (sound hosts6952) (sound hosts6956))) (join (join (sound hosts6960) (sound hosts6964)) (join (sound hosts6968) (sound hosts6972)))))
end TuranK4Minus.StrongChecks7.B108
