import TuranK4Minus.StrongHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.StrongChecks7.B80
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts5120 : run (StrongHost.check) 5120 4 = true := by decide +kernel
private theorem hosts5124 : run (StrongHost.check) 5124 4 = true := by decide +kernel
private theorem hosts5128 : run (StrongHost.check) 5128 4 = true := by decide +kernel
private theorem hosts5132 : run (StrongHost.check) 5132 4 = true := by decide +kernel
private theorem hosts5136 : run (StrongHost.check) 5136 4 = true := by decide +kernel
private theorem hosts5140 : run (StrongHost.check) 5140 4 = true := by decide +kernel
private theorem hosts5144 : run (StrongHost.check) 5144 4 = true := by decide +kernel
private theorem hosts5148 : run (StrongHost.check) 5148 4 = true := by decide +kernel
private theorem hosts5152 : run (StrongHost.check) 5152 4 = true := by decide +kernel
private theorem hosts5156 : run (StrongHost.check) 5156 4 = true := by decide +kernel
private theorem hosts5160 : run (StrongHost.check) 5160 4 = true := by decide +kernel
private theorem hosts5164 : run (StrongHost.check) 5164 4 = true := by decide +kernel
private theorem hosts5168 : run (StrongHost.check) 5168 4 = true := by decide +kernel
private theorem hosts5172 : run (StrongHost.check) 5172 4 = true := by decide +kernel
private theorem hosts5176 : run (StrongHost.check) 5176 4 = true := by decide +kernel
private theorem hosts5180 : run (StrongHost.check) 5180 4 = true := by decide +kernel
theorem hosts : Span (StrongHost.check) 5120 5184 := (join (join (join (join (sound hosts5120) (sound hosts5124)) (join (sound hosts5128) (sound hosts5132))) (join (join (sound hosts5136) (sound hosts5140)) (join (sound hosts5144) (sound hosts5148)))) (join (join (join (sound hosts5152) (sound hosts5156)) (join (sound hosts5160) (sound hosts5164))) (join (join (sound hosts5168) (sound hosts5172)) (join (sound hosts5176) (sound hosts5180)))))
end TuranK4Minus.StrongChecks7.B80
