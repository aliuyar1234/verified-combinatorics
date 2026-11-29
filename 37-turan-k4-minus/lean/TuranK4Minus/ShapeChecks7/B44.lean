import TuranK4Minus.FastFive
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B44
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five4224 : run (FastFive.check .five) 4224 4 = true := by decide +kernel
private theorem five4228 : run (FastFive.check .five) 4228 4 = true := by decide +kernel
private theorem five4232 : run (FastFive.check .five) 4232 4 = true := by decide +kernel
private theorem five4236 : run (FastFive.check .five) 4236 4 = true := by decide +kernel
private theorem five4240 : run (FastFive.check .five) 4240 4 = true := by decide +kernel
private theorem five4244 : run (FastFive.check .five) 4244 4 = true := by decide +kernel
private theorem five4248 : run (FastFive.check .five) 4248 4 = true := by decide +kernel
private theorem five4252 : run (FastFive.check .five) 4252 4 = true := by decide +kernel
private theorem five4256 : run (FastFive.check .five) 4256 4 = true := by decide +kernel
private theorem five4260 : run (FastFive.check .five) 4260 4 = true := by decide +kernel
private theorem five4264 : run (FastFive.check .five) 4264 4 = true := by decide +kernel
private theorem five4268 : run (FastFive.check .five) 4268 4 = true := by decide +kernel
private theorem five4272 : run (FastFive.check .five) 4272 4 = true := by decide +kernel
private theorem five4276 : run (FastFive.check .five) 4276 4 = true := by decide +kernel
private theorem five4280 : run (FastFive.check .five) 4280 4 = true := by decide +kernel
private theorem five4284 : run (FastFive.check .five) 4284 4 = true := by decide +kernel
private theorem five4288 : run (FastFive.check .five) 4288 4 = true := by decide +kernel
private theorem five4292 : run (FastFive.check .five) 4292 4 = true := by decide +kernel
private theorem five4296 : run (FastFive.check .five) 4296 4 = true := by decide +kernel
private theorem five4300 : run (FastFive.check .five) 4300 4 = true := by decide +kernel
private theorem five4304 : run (FastFive.check .five) 4304 4 = true := by decide +kernel
private theorem five4308 : run (FastFive.check .five) 4308 4 = true := by decide +kernel
private theorem five4312 : run (FastFive.check .five) 4312 4 = true := by decide +kernel
private theorem five4316 : run (FastFive.check .five) 4316 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 4224 4320 := by
  intro i lo hi
  rw [← FastFive.check_eq]
  exact ((join (join (join (join (sound five4224) (join (sound five4228) (sound five4232))) (join (sound five4236) (join (sound five4240) (sound five4244)))) (join (join (sound five4248) (join (sound five4252) (sound five4256))) (join (sound five4260) (join (sound five4264) (sound five4268))))) (join (join (join (sound five4272) (join (sound five4276) (sound five4280))) (join (sound five4284) (join (sound five4288) (sound five4292)))) (join (join (sound five4296) (join (sound five4300) (sound five4304))) (join (sound five4308) (join (sound five4312) (sound five4316)))))) : Span (FastFive.check .five) 4224 4320) i lo hi
end TuranK4Minus.ShapeChecks7.B44
