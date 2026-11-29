import TuranK4Minus.FastGram
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B188
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five18048 : run (FastGram.check) 18048 4 = true := by decide +kernel
private theorem five18052 : run (FastGram.check) 18052 4 = true := by decide +kernel
private theorem five18056 : run (FastGram.check) 18056 4 = true := by decide +kernel
private theorem five18060 : run (FastGram.check) 18060 4 = true := by decide +kernel
private theorem five18064 : run (FastGram.check) 18064 4 = true := by decide +kernel
private theorem five18068 : run (FastGram.check) 18068 4 = true := by decide +kernel
private theorem five18072 : run (FastGram.check) 18072 4 = true := by decide +kernel
private theorem five18076 : run (FastGram.check) 18076 4 = true := by decide +kernel
private theorem five18080 : run (FastGram.check) 18080 4 = true := by decide +kernel
private theorem five18084 : run (FastGram.check) 18084 4 = true := by decide +kernel
private theorem five18088 : run (FastGram.check) 18088 4 = true := by decide +kernel
private theorem five18092 : run (FastGram.check) 18092 4 = true := by decide +kernel
private theorem five18096 : run (FastGram.check) 18096 4 = true := by decide +kernel
private theorem five18100 : run (FastGram.check) 18100 4 = true := by decide +kernel
private theorem five18104 : run (FastGram.check) 18104 4 = true := by decide +kernel
private theorem five18108 : run (FastGram.check) 18108 4 = true := by decide +kernel
private theorem five18112 : run (FastGram.check) 18112 4 = true := by decide +kernel
private theorem five18116 : run (FastGram.check) 18116 4 = true := by decide +kernel
private theorem five18120 : run (FastGram.check) 18120 4 = true := by decide +kernel
private theorem five18124 : run (FastGram.check) 18124 4 = true := by decide +kernel
private theorem five18128 : run (FastGram.check) 18128 4 = true := by decide +kernel
private theorem five18132 : run (FastGram.check) 18132 4 = true := by decide +kernel
private theorem five18136 : run (FastGram.check) 18136 4 = true := by decide +kernel
private theorem five18140 : run (FastGram.check) 18140 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 18048 18144 := by
  intro i lo hi
  rw [← FastGram.check_eq]
  exact ((join (join (join (join (sound five18048) (join (sound five18052) (sound five18056))) (join (sound five18060) (join (sound five18064) (sound five18068)))) (join (join (sound five18072) (join (sound five18076) (sound five18080))) (join (sound five18084) (join (sound five18088) (sound five18092))))) (join (join (join (sound five18096) (join (sound five18100) (sound five18104))) (join (sound five18108) (join (sound five18112) (sound five18116)))) (join (join (sound five18120) (join (sound five18124) (sound five18128))) (join (sound five18132) (join (sound five18136) (sound five18140)))))) : Span (FastGram.check) 18048 18144) i lo hi
end TuranK4Minus.ShapeChecks7.B188
