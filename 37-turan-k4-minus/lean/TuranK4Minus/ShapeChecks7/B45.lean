import TuranK4Minus.FastFive
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B45
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five4320 : run (FastFive.check .five) 4320 4 = true := by decide +kernel
private theorem five4324 : run (FastFive.check .five) 4324 4 = true := by decide +kernel
private theorem five4328 : run (FastFive.check .five) 4328 4 = true := by decide +kernel
private theorem five4332 : run (FastFive.check .five) 4332 4 = true := by decide +kernel
private theorem five4336 : run (FastFive.check .five) 4336 4 = true := by decide +kernel
private theorem five4340 : run (FastFive.check .five) 4340 4 = true := by decide +kernel
private theorem five4344 : run (FastFive.check .five) 4344 4 = true := by decide +kernel
private theorem five4348 : run (FastFive.check .five) 4348 4 = true := by decide +kernel
private theorem five4352 : run (FastFive.check .five) 4352 4 = true := by decide +kernel
private theorem five4356 : run (FastFive.check .five) 4356 4 = true := by decide +kernel
private theorem five4360 : run (FastFive.check .five) 4360 4 = true := by decide +kernel
private theorem five4364 : run (FastFive.check .five) 4364 4 = true := by decide +kernel
private theorem five4368 : run (FastFive.check .five) 4368 4 = true := by decide +kernel
private theorem five4372 : run (FastFive.check .five) 4372 4 = true := by decide +kernel
private theorem five4376 : run (FastFive.check .five) 4376 4 = true := by decide +kernel
private theorem five4380 : run (FastFive.check .five) 4380 4 = true := by decide +kernel
private theorem five4384 : run (FastFive.check .five) 4384 4 = true := by decide +kernel
private theorem five4388 : run (FastFive.check .five) 4388 4 = true := by decide +kernel
private theorem five4392 : run (FastFive.check .five) 4392 4 = true := by decide +kernel
private theorem five4396 : run (FastFive.check .five) 4396 4 = true := by decide +kernel
private theorem five4400 : run (FastFive.check .five) 4400 4 = true := by decide +kernel
private theorem five4404 : run (FastFive.check .five) 4404 4 = true := by decide +kernel
private theorem five4408 : run (FastFive.check .five) 4408 4 = true := by decide +kernel
private theorem five4412 : run (FastFive.check .five) 4412 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 4320 4416 := by
  intro i lo hi
  rw [← FastFive.check_eq]
  exact ((join (join (join (join (sound five4320) (join (sound five4324) (sound five4328))) (join (sound five4332) (join (sound five4336) (sound five4340)))) (join (join (sound five4344) (join (sound five4348) (sound five4352))) (join (sound five4356) (join (sound five4360) (sound five4364))))) (join (join (join (sound five4368) (join (sound five4372) (sound five4376))) (join (sound five4380) (join (sound five4384) (sound five4388)))) (join (join (sound five4392) (join (sound five4396) (sound five4400))) (join (sound five4404) (join (sound five4408) (sound five4412)))))) : Span (FastFive.check .five) 4320 4416) i lo hi
end TuranK4Minus.ShapeChecks7.B45
