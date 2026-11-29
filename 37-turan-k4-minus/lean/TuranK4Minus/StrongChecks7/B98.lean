import TuranK4Minus.StrongHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.StrongChecks7.B98
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts6272 : run (StrongHost.check) 6272 4 = true := by decide +kernel
private theorem hosts6276 : run (StrongHost.check) 6276 4 = true := by decide +kernel
private theorem hosts6280 : run (StrongHost.check) 6280 4 = true := by decide +kernel
private theorem hosts6284 : run (StrongHost.check) 6284 4 = true := by decide +kernel
private theorem hosts6288 : run (StrongHost.check) 6288 4 = true := by decide +kernel
private theorem hosts6292 : run (StrongHost.check) 6292 4 = true := by decide +kernel
private theorem hosts6296 : run (StrongHost.check) 6296 4 = true := by decide +kernel
private theorem hosts6300 : run (StrongHost.check) 6300 4 = true := by decide +kernel
private theorem hosts6304 : run (StrongHost.check) 6304 4 = true := by decide +kernel
private theorem hosts6308 : run (StrongHost.check) 6308 4 = true := by decide +kernel
private theorem hosts6312 : run (StrongHost.check) 6312 4 = true := by decide +kernel
private theorem hosts6316 : run (StrongHost.check) 6316 4 = true := by decide +kernel
private theorem hosts6320 : run (StrongHost.check) 6320 4 = true := by decide +kernel
private theorem hosts6324 : run (StrongHost.check) 6324 4 = true := by decide +kernel
private theorem hosts6328 : run (StrongHost.check) 6328 4 = true := by decide +kernel
private theorem hosts6332 : run (StrongHost.check) 6332 4 = true := by decide +kernel
theorem hosts : Span (StrongHost.check) 6272 6336 := (join (join (join (join (sound hosts6272) (sound hosts6276)) (join (sound hosts6280) (sound hosts6284))) (join (join (sound hosts6288) (sound hosts6292)) (join (sound hosts6296) (sound hosts6300)))) (join (join (join (sound hosts6304) (sound hosts6308)) (join (sound hosts6312) (sound hosts6316))) (join (join (sound hosts6320) (sound hosts6324)) (join (sound hosts6328) (sound hosts6332)))))
end TuranK4Minus.StrongChecks7.B98
