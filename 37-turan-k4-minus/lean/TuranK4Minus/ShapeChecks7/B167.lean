import TuranK4Minus.FastGram
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B167
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five16032 : run (FastGram.check) 16032 4 = true := by decide +kernel
private theorem five16036 : run (FastGram.check) 16036 4 = true := by decide +kernel
private theorem five16040 : run (FastGram.check) 16040 4 = true := by decide +kernel
private theorem five16044 : run (FastGram.check) 16044 4 = true := by decide +kernel
private theorem five16048 : run (FastGram.check) 16048 4 = true := by decide +kernel
private theorem five16052 : run (FastGram.check) 16052 4 = true := by decide +kernel
private theorem five16056 : run (FastGram.check) 16056 4 = true := by decide +kernel
private theorem five16060 : run (FastGram.check) 16060 4 = true := by decide +kernel
private theorem five16064 : run (FastGram.check) 16064 4 = true := by decide +kernel
private theorem five16068 : run (FastGram.check) 16068 4 = true := by decide +kernel
private theorem five16072 : run (FastGram.check) 16072 4 = true := by decide +kernel
private theorem five16076 : run (FastGram.check) 16076 4 = true := by decide +kernel
private theorem five16080 : run (FastGram.check) 16080 4 = true := by decide +kernel
private theorem five16084 : run (FastGram.check) 16084 4 = true := by decide +kernel
private theorem five16088 : run (FastGram.check) 16088 4 = true := by decide +kernel
private theorem five16092 : run (FastGram.check) 16092 4 = true := by decide +kernel
private theorem five16096 : run (FastGram.check) 16096 4 = true := by decide +kernel
private theorem five16100 : run (FastGram.check) 16100 4 = true := by decide +kernel
private theorem five16104 : run (FastGram.check) 16104 4 = true := by decide +kernel
private theorem five16108 : run (FastGram.check) 16108 4 = true := by decide +kernel
private theorem five16112 : run (FastGram.check) 16112 4 = true := by decide +kernel
private theorem five16116 : run (FastGram.check) 16116 4 = true := by decide +kernel
private theorem five16120 : run (FastGram.check) 16120 4 = true := by decide +kernel
private theorem five16124 : run (FastGram.check) 16124 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 16032 16128 := by
  intro i lo hi
  rw [← FastGram.check_eq]
  exact ((join (join (join (join (sound five16032) (join (sound five16036) (sound five16040))) (join (sound five16044) (join (sound five16048) (sound five16052)))) (join (join (sound five16056) (join (sound five16060) (sound five16064))) (join (sound five16068) (join (sound five16072) (sound five16076))))) (join (join (join (sound five16080) (join (sound five16084) (sound five16088))) (join (sound five16092) (join (sound five16096) (sound five16100)))) (join (join (sound five16104) (join (sound five16108) (sound five16112))) (join (sound five16116) (join (sound five16120) (sound five16124)))))) : Span (FastGram.check) 16032 16128) i lo hi
end TuranK4Minus.ShapeChecks7.B167
