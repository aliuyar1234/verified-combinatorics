import TuranK4Minus.StrongHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.StrongChecks7.B47
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts3008 : run (StrongHost.check) 3008 4 = true := by decide +kernel
private theorem hosts3012 : run (StrongHost.check) 3012 4 = true := by decide +kernel
private theorem hosts3016 : run (StrongHost.check) 3016 4 = true := by decide +kernel
private theorem hosts3020 : run (StrongHost.check) 3020 4 = true := by decide +kernel
private theorem hosts3024 : run (StrongHost.check) 3024 4 = true := by decide +kernel
private theorem hosts3028 : run (StrongHost.check) 3028 4 = true := by decide +kernel
private theorem hosts3032 : run (StrongHost.check) 3032 4 = true := by decide +kernel
private theorem hosts3036 : run (StrongHost.check) 3036 4 = true := by decide +kernel
private theorem hosts3040 : run (StrongHost.check) 3040 4 = true := by decide +kernel
private theorem hosts3044 : run (StrongHost.check) 3044 4 = true := by decide +kernel
private theorem hosts3048 : run (StrongHost.check) 3048 4 = true := by decide +kernel
private theorem hosts3052 : run (StrongHost.check) 3052 4 = true := by decide +kernel
private theorem hosts3056 : run (StrongHost.check) 3056 4 = true := by decide +kernel
private theorem hosts3060 : run (StrongHost.check) 3060 4 = true := by decide +kernel
private theorem hosts3064 : run (StrongHost.check) 3064 4 = true := by decide +kernel
private theorem hosts3068 : run (StrongHost.check) 3068 4 = true := by decide +kernel
theorem hosts : Span (StrongHost.check) 3008 3072 := (join (join (join (join (sound hosts3008) (sound hosts3012)) (join (sound hosts3016) (sound hosts3020))) (join (join (sound hosts3024) (sound hosts3028)) (join (sound hosts3032) (sound hosts3036)))) (join (join (join (sound hosts3040) (sound hosts3044)) (join (sound hosts3048) (sound hosts3052))) (join (join (sound hosts3056) (sound hosts3060)) (join (sound hosts3064) (sound hosts3068)))))
end TuranK4Minus.StrongChecks7.B47
