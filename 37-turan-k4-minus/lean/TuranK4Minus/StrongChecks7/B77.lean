import TuranK4Minus.StrongHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.StrongChecks7.B77
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts4928 : run (StrongHost.check) 4928 4 = true := by decide +kernel
private theorem hosts4932 : run (StrongHost.check) 4932 4 = true := by decide +kernel
private theorem hosts4936 : run (StrongHost.check) 4936 4 = true := by decide +kernel
private theorem hosts4940 : run (StrongHost.check) 4940 4 = true := by decide +kernel
private theorem hosts4944 : run (StrongHost.check) 4944 4 = true := by decide +kernel
private theorem hosts4948 : run (StrongHost.check) 4948 4 = true := by decide +kernel
private theorem hosts4952 : run (StrongHost.check) 4952 4 = true := by decide +kernel
private theorem hosts4956 : run (StrongHost.check) 4956 4 = true := by decide +kernel
private theorem hosts4960 : run (StrongHost.check) 4960 4 = true := by decide +kernel
private theorem hosts4964 : run (StrongHost.check) 4964 4 = true := by decide +kernel
private theorem hosts4968 : run (StrongHost.check) 4968 4 = true := by decide +kernel
private theorem hosts4972 : run (StrongHost.check) 4972 4 = true := by decide +kernel
private theorem hosts4976 : run (StrongHost.check) 4976 4 = true := by decide +kernel
private theorem hosts4980 : run (StrongHost.check) 4980 4 = true := by decide +kernel
private theorem hosts4984 : run (StrongHost.check) 4984 4 = true := by decide +kernel
private theorem hosts4988 : run (StrongHost.check) 4988 4 = true := by decide +kernel
theorem hosts : Span (StrongHost.check) 4928 4992 := (join (join (join (join (sound hosts4928) (sound hosts4932)) (join (sound hosts4936) (sound hosts4940))) (join (join (sound hosts4944) (sound hosts4948)) (join (sound hosts4952) (sound hosts4956)))) (join (join (join (sound hosts4960) (sound hosts4964)) (join (sound hosts4968) (sound hosts4972))) (join (join (sound hosts4976) (sound hosts4980)) (join (sound hosts4984) (sound hosts4988)))))
end TuranK4Minus.StrongChecks7.B77
