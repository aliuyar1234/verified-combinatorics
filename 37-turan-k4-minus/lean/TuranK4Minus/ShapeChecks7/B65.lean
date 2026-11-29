import TuranK4Minus.FastFive
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B65
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five6240 : run (FastFive.check .five) 6240 4 = true := by decide +kernel
private theorem five6244 : run (FastFive.check .five) 6244 4 = true := by decide +kernel
private theorem five6248 : run (FastFive.check .five) 6248 4 = true := by decide +kernel
private theorem five6252 : run (FastFive.check .five) 6252 4 = true := by decide +kernel
private theorem five6256 : run (FastFive.check .five) 6256 4 = true := by decide +kernel
private theorem five6260 : run (FastFive.check .five) 6260 4 = true := by decide +kernel
private theorem five6264 : run (FastFive.check .five) 6264 4 = true := by decide +kernel
private theorem five6268 : run (FastFive.check .five) 6268 4 = true := by decide +kernel
private theorem five6272 : run (FastFive.check .five) 6272 4 = true := by decide +kernel
private theorem five6276 : run (FastFive.check .five) 6276 4 = true := by decide +kernel
private theorem five6280 : run (FastFive.check .five) 6280 4 = true := by decide +kernel
private theorem five6284 : run (FastFive.check .five) 6284 4 = true := by decide +kernel
private theorem five6288 : run (FastFive.check .five) 6288 4 = true := by decide +kernel
private theorem five6292 : run (FastFive.check .five) 6292 4 = true := by decide +kernel
private theorem five6296 : run (FastFive.check .five) 6296 4 = true := by decide +kernel
private theorem five6300 : run (FastFive.check .five) 6300 4 = true := by decide +kernel
private theorem five6304 : run (FastFive.check .five) 6304 4 = true := by decide +kernel
private theorem five6308 : run (FastFive.check .five) 6308 4 = true := by decide +kernel
private theorem five6312 : run (FastFive.check .five) 6312 4 = true := by decide +kernel
private theorem five6316 : run (FastFive.check .five) 6316 4 = true := by decide +kernel
private theorem five6320 : run (FastFive.check .five) 6320 4 = true := by decide +kernel
private theorem five6324 : run (FastFive.check .five) 6324 4 = true := by decide +kernel
private theorem five6328 : run (FastFive.check .five) 6328 4 = true := by decide +kernel
private theorem five6332 : run (FastFive.check .five) 6332 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 6240 6336 := by
  intro i lo hi
  rw [← FastFive.check_eq]
  exact ((join (join (join (join (sound five6240) (join (sound five6244) (sound five6248))) (join (sound five6252) (join (sound five6256) (sound five6260)))) (join (join (sound five6264) (join (sound five6268) (sound five6272))) (join (sound five6276) (join (sound five6280) (sound five6284))))) (join (join (join (sound five6288) (join (sound five6292) (sound five6296))) (join (sound five6300) (join (sound five6304) (sound five6308)))) (join (join (sound five6312) (join (sound five6316) (sound five6320))) (join (sound five6324) (join (sound five6328) (sound five6332)))))) : Span (FastFive.check .five) 6240 6336) i lo hi
end TuranK4Minus.ShapeChecks7.B65
