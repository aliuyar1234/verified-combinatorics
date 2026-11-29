import TuranK4Minus.StrongHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.StrongChecks7.B87
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts5568 : run (StrongHost.check) 5568 4 = true := by decide +kernel
private theorem hosts5572 : run (StrongHost.check) 5572 4 = true := by decide +kernel
private theorem hosts5576 : run (StrongHost.check) 5576 4 = true := by decide +kernel
private theorem hosts5580 : run (StrongHost.check) 5580 4 = true := by decide +kernel
private theorem hosts5584 : run (StrongHost.check) 5584 4 = true := by decide +kernel
private theorem hosts5588 : run (StrongHost.check) 5588 4 = true := by decide +kernel
private theorem hosts5592 : run (StrongHost.check) 5592 4 = true := by decide +kernel
private theorem hosts5596 : run (StrongHost.check) 5596 4 = true := by decide +kernel
private theorem hosts5600 : run (StrongHost.check) 5600 4 = true := by decide +kernel
private theorem hosts5604 : run (StrongHost.check) 5604 4 = true := by decide +kernel
private theorem hosts5608 : run (StrongHost.check) 5608 4 = true := by decide +kernel
private theorem hosts5612 : run (StrongHost.check) 5612 4 = true := by decide +kernel
private theorem hosts5616 : run (StrongHost.check) 5616 4 = true := by decide +kernel
private theorem hosts5620 : run (StrongHost.check) 5620 4 = true := by decide +kernel
private theorem hosts5624 : run (StrongHost.check) 5624 4 = true := by decide +kernel
private theorem hosts5628 : run (StrongHost.check) 5628 4 = true := by decide +kernel
theorem hosts : Span (StrongHost.check) 5568 5632 := (join (join (join (join (sound hosts5568) (sound hosts5572)) (join (sound hosts5576) (sound hosts5580))) (join (join (sound hosts5584) (sound hosts5588)) (join (sound hosts5592) (sound hosts5596)))) (join (join (join (sound hosts5600) (sound hosts5604)) (join (sound hosts5608) (sound hosts5612))) (join (join (sound hosts5616) (sound hosts5620)) (join (sound hosts5624) (sound hosts5628)))))
end TuranK4Minus.StrongChecks7.B87
