import TuranK4Minus.FastFive
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B63
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five6048 : run (FastFive.check .five) 6048 4 = true := by decide +kernel
private theorem five6052 : run (FastFive.check .five) 6052 4 = true := by decide +kernel
private theorem five6056 : run (FastFive.check .five) 6056 4 = true := by decide +kernel
private theorem five6060 : run (FastFive.check .five) 6060 4 = true := by decide +kernel
private theorem five6064 : run (FastFive.check .five) 6064 4 = true := by decide +kernel
private theorem five6068 : run (FastFive.check .five) 6068 4 = true := by decide +kernel
private theorem five6072 : run (FastFive.check .five) 6072 4 = true := by decide +kernel
private theorem five6076 : run (FastFive.check .five) 6076 4 = true := by decide +kernel
private theorem five6080 : run (FastFive.check .five) 6080 4 = true := by decide +kernel
private theorem five6084 : run (FastFive.check .five) 6084 4 = true := by decide +kernel
private theorem five6088 : run (FastFive.check .five) 6088 4 = true := by decide +kernel
private theorem five6092 : run (FastFive.check .five) 6092 4 = true := by decide +kernel
private theorem five6096 : run (FastFive.check .five) 6096 4 = true := by decide +kernel
private theorem five6100 : run (FastFive.check .five) 6100 4 = true := by decide +kernel
private theorem five6104 : run (FastFive.check .five) 6104 4 = true := by decide +kernel
private theorem five6108 : run (FastFive.check .five) 6108 4 = true := by decide +kernel
private theorem five6112 : run (FastFive.check .five) 6112 4 = true := by decide +kernel
private theorem five6116 : run (FastFive.check .five) 6116 4 = true := by decide +kernel
private theorem five6120 : run (FastFive.check .five) 6120 4 = true := by decide +kernel
private theorem five6124 : run (FastFive.check .five) 6124 4 = true := by decide +kernel
private theorem five6128 : run (FastFive.check .five) 6128 4 = true := by decide +kernel
private theorem five6132 : run (FastFive.check .five) 6132 4 = true := by decide +kernel
private theorem five6136 : run (FastFive.check .five) 6136 4 = true := by decide +kernel
private theorem five6140 : run (FastFive.check .five) 6140 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 6048 6144 := by
  intro i lo hi
  rw [← FastFive.check_eq]
  exact ((join (join (join (join (sound five6048) (join (sound five6052) (sound five6056))) (join (sound five6060) (join (sound five6064) (sound five6068)))) (join (join (sound five6072) (join (sound five6076) (sound five6080))) (join (sound five6084) (join (sound five6088) (sound five6092))))) (join (join (join (sound five6096) (join (sound five6100) (sound five6104))) (join (sound five6108) (join (sound five6112) (sound five6116)))) (join (join (sound five6120) (join (sound five6124) (sound five6128))) (join (sound five6132) (join (sound five6136) (sound five6140)))))) : Span (FastFive.check .five) 6048 6144) i lo hi
end TuranK4Minus.ShapeChecks7.B63
