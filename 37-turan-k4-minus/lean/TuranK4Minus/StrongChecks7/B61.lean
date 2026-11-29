import TuranK4Minus.StrongHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.StrongChecks7.B61
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts3904 : run (StrongHost.check) 3904 4 = true := by decide +kernel
private theorem hosts3908 : run (StrongHost.check) 3908 4 = true := by decide +kernel
private theorem hosts3912 : run (StrongHost.check) 3912 4 = true := by decide +kernel
private theorem hosts3916 : run (StrongHost.check) 3916 4 = true := by decide +kernel
private theorem hosts3920 : run (StrongHost.check) 3920 4 = true := by decide +kernel
private theorem hosts3924 : run (StrongHost.check) 3924 4 = true := by decide +kernel
private theorem hosts3928 : run (StrongHost.check) 3928 4 = true := by decide +kernel
private theorem hosts3932 : run (StrongHost.check) 3932 4 = true := by decide +kernel
private theorem hosts3936 : run (StrongHost.check) 3936 4 = true := by decide +kernel
private theorem hosts3940 : run (StrongHost.check) 3940 4 = true := by decide +kernel
private theorem hosts3944 : run (StrongHost.check) 3944 4 = true := by decide +kernel
private theorem hosts3948 : run (StrongHost.check) 3948 4 = true := by decide +kernel
private theorem hosts3952 : run (StrongHost.check) 3952 4 = true := by decide +kernel
private theorem hosts3956 : run (StrongHost.check) 3956 4 = true := by decide +kernel
private theorem hosts3960 : run (StrongHost.check) 3960 4 = true := by decide +kernel
private theorem hosts3964 : run (StrongHost.check) 3964 4 = true := by decide +kernel
theorem hosts : Span (StrongHost.check) 3904 3968 := (join (join (join (join (sound hosts3904) (sound hosts3908)) (join (sound hosts3912) (sound hosts3916))) (join (join (sound hosts3920) (sound hosts3924)) (join (sound hosts3928) (sound hosts3932)))) (join (join (join (sound hosts3936) (sound hosts3940)) (join (sound hosts3944) (sound hosts3948))) (join (join (sound hosts3952) (sound hosts3956)) (join (sound hosts3960) (sound hosts3964)))))
end TuranK4Minus.StrongChecks7.B61
