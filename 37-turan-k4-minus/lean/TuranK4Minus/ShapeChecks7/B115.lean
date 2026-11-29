import TuranK4Minus.FastGram
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B115
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five11040 : run (FastGram.check) 11040 4 = true := by decide +kernel
private theorem five11044 : run (FastGram.check) 11044 4 = true := by decide +kernel
private theorem five11048 : run (FastGram.check) 11048 4 = true := by decide +kernel
private theorem five11052 : run (FastGram.check) 11052 4 = true := by decide +kernel
private theorem five11056 : run (FastGram.check) 11056 4 = true := by decide +kernel
private theorem five11060 : run (FastGram.check) 11060 4 = true := by decide +kernel
private theorem five11064 : run (FastGram.check) 11064 4 = true := by decide +kernel
private theorem five11068 : run (FastGram.check) 11068 4 = true := by decide +kernel
private theorem five11072 : run (FastGram.check) 11072 4 = true := by decide +kernel
private theorem five11076 : run (FastGram.check) 11076 4 = true := by decide +kernel
private theorem five11080 : run (FastGram.check) 11080 4 = true := by decide +kernel
private theorem five11084 : run (FastGram.check) 11084 4 = true := by decide +kernel
private theorem five11088 : run (FastGram.check) 11088 4 = true := by decide +kernel
private theorem five11092 : run (FastGram.check) 11092 4 = true := by decide +kernel
private theorem five11096 : run (FastGram.check) 11096 4 = true := by decide +kernel
private theorem five11100 : run (FastGram.check) 11100 4 = true := by decide +kernel
private theorem five11104 : run (FastGram.check) 11104 4 = true := by decide +kernel
private theorem five11108 : run (FastGram.check) 11108 4 = true := by decide +kernel
private theorem five11112 : run (FastGram.check) 11112 4 = true := by decide +kernel
private theorem five11116 : run (FastGram.check) 11116 4 = true := by decide +kernel
private theorem five11120 : run (FastGram.check) 11120 4 = true := by decide +kernel
private theorem five11124 : run (FastGram.check) 11124 4 = true := by decide +kernel
private theorem five11128 : run (FastGram.check) 11128 4 = true := by decide +kernel
private theorem five11132 : run (FastGram.check) 11132 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 11040 11136 := by
  intro i lo hi
  rw [← FastGram.check_eq]
  exact ((join (join (join (join (sound five11040) (join (sound five11044) (sound five11048))) (join (sound five11052) (join (sound five11056) (sound five11060)))) (join (join (sound five11064) (join (sound five11068) (sound five11072))) (join (sound five11076) (join (sound five11080) (sound five11084))))) (join (join (join (sound five11088) (join (sound five11092) (sound five11096))) (join (sound five11100) (join (sound five11104) (sound five11108)))) (join (join (sound five11112) (join (sound five11116) (sound five11120))) (join (sound five11124) (join (sound five11128) (sound five11132)))))) : Span (FastGram.check) 11040 11136) i lo hi
end TuranK4Minus.ShapeChecks7.B115
