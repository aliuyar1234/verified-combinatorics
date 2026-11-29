import TuranK4Minus.FastFive
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B43
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five4128 : run (FastFive.check .five) 4128 4 = true := by decide +kernel
private theorem five4132 : run (FastFive.check .five) 4132 4 = true := by decide +kernel
private theorem five4136 : run (FastFive.check .five) 4136 4 = true := by decide +kernel
private theorem five4140 : run (FastFive.check .five) 4140 4 = true := by decide +kernel
private theorem five4144 : run (FastFive.check .five) 4144 4 = true := by decide +kernel
private theorem five4148 : run (FastFive.check .five) 4148 4 = true := by decide +kernel
private theorem five4152 : run (FastFive.check .five) 4152 4 = true := by decide +kernel
private theorem five4156 : run (FastFive.check .five) 4156 4 = true := by decide +kernel
private theorem five4160 : run (FastFive.check .five) 4160 4 = true := by decide +kernel
private theorem five4164 : run (FastFive.check .five) 4164 4 = true := by decide +kernel
private theorem five4168 : run (FastFive.check .five) 4168 4 = true := by decide +kernel
private theorem five4172 : run (FastFive.check .five) 4172 4 = true := by decide +kernel
private theorem five4176 : run (FastFive.check .five) 4176 4 = true := by decide +kernel
private theorem five4180 : run (FastFive.check .five) 4180 4 = true := by decide +kernel
private theorem five4184 : run (FastFive.check .five) 4184 4 = true := by decide +kernel
private theorem five4188 : run (FastFive.check .five) 4188 4 = true := by decide +kernel
private theorem five4192 : run (FastFive.check .five) 4192 4 = true := by decide +kernel
private theorem five4196 : run (FastFive.check .five) 4196 4 = true := by decide +kernel
private theorem five4200 : run (FastFive.check .five) 4200 4 = true := by decide +kernel
private theorem five4204 : run (FastFive.check .five) 4204 4 = true := by decide +kernel
private theorem five4208 : run (FastFive.check .five) 4208 4 = true := by decide +kernel
private theorem five4212 : run (FastFive.check .five) 4212 4 = true := by decide +kernel
private theorem five4216 : run (FastFive.check .five) 4216 4 = true := by decide +kernel
private theorem five4220 : run (FastFive.check .five) 4220 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 4128 4224 := by
  intro i lo hi
  rw [← FastFive.check_eq]
  exact ((join (join (join (join (sound five4128) (join (sound five4132) (sound five4136))) (join (sound five4140) (join (sound five4144) (sound five4148)))) (join (join (sound five4152) (join (sound five4156) (sound five4160))) (join (sound five4164) (join (sound five4168) (sound five4172))))) (join (join (join (sound five4176) (join (sound five4180) (sound five4184))) (join (sound five4188) (join (sound five4192) (sound five4196)))) (join (join (sound five4200) (join (sound five4204) (sound five4208))) (join (sound five4212) (join (sound five4216) (sound five4220)))))) : Span (FastFive.check .five) 4128 4224) i lo hi
end TuranK4Minus.ShapeChecks7.B43
