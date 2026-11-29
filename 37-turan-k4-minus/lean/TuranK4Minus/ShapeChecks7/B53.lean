import TuranK4Minus.FastFive
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B53
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five5088 : run (FastFive.check .five) 5088 4 = true := by decide +kernel
private theorem five5092 : run (FastFive.check .five) 5092 4 = true := by decide +kernel
private theorem five5096 : run (FastFive.check .five) 5096 4 = true := by decide +kernel
private theorem five5100 : run (FastFive.check .five) 5100 4 = true := by decide +kernel
private theorem five5104 : run (FastFive.check .five) 5104 4 = true := by decide +kernel
private theorem five5108 : run (FastFive.check .five) 5108 4 = true := by decide +kernel
private theorem five5112 : run (FastFive.check .five) 5112 4 = true := by decide +kernel
private theorem five5116 : run (FastFive.check .five) 5116 4 = true := by decide +kernel
private theorem five5120 : run (FastFive.check .five) 5120 4 = true := by decide +kernel
private theorem five5124 : run (FastFive.check .five) 5124 4 = true := by decide +kernel
private theorem five5128 : run (FastFive.check .five) 5128 4 = true := by decide +kernel
private theorem five5132 : run (FastFive.check .five) 5132 4 = true := by decide +kernel
private theorem five5136 : run (FastFive.check .five) 5136 4 = true := by decide +kernel
private theorem five5140 : run (FastFive.check .five) 5140 4 = true := by decide +kernel
private theorem five5144 : run (FastFive.check .five) 5144 4 = true := by decide +kernel
private theorem five5148 : run (FastFive.check .five) 5148 4 = true := by decide +kernel
private theorem five5152 : run (FastFive.check .five) 5152 4 = true := by decide +kernel
private theorem five5156 : run (FastFive.check .five) 5156 4 = true := by decide +kernel
private theorem five5160 : run (FastFive.check .five) 5160 4 = true := by decide +kernel
private theorem five5164 : run (FastFive.check .five) 5164 4 = true := by decide +kernel
private theorem five5168 : run (FastFive.check .five) 5168 4 = true := by decide +kernel
private theorem five5172 : run (FastFive.check .five) 5172 4 = true := by decide +kernel
private theorem five5176 : run (FastFive.check .five) 5176 4 = true := by decide +kernel
private theorem five5180 : run (FastFive.check .five) 5180 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 5088 5184 := by
  intro i lo hi
  rw [← FastFive.check_eq]
  exact ((join (join (join (join (sound five5088) (join (sound five5092) (sound five5096))) (join (sound five5100) (join (sound five5104) (sound five5108)))) (join (join (sound five5112) (join (sound five5116) (sound five5120))) (join (sound five5124) (join (sound five5128) (sound five5132))))) (join (join (join (sound five5136) (join (sound five5140) (sound five5144))) (join (sound five5148) (join (sound five5152) (sound five5156)))) (join (join (sound five5160) (join (sound five5164) (sound five5168))) (join (sound five5172) (join (sound five5176) (sound five5180)))))) : Span (FastFive.check .five) 5088 5184) i lo hi
end TuranK4Minus.ShapeChecks7.B53
