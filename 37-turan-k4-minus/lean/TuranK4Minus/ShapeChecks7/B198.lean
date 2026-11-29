import TuranK4Minus.FastGram
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B198
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five19008 : run (FastGram.check) 19008 4 = true := by decide +kernel
private theorem five19012 : run (FastGram.check) 19012 4 = true := by decide +kernel
private theorem five19016 : run (FastGram.check) 19016 4 = true := by decide +kernel
private theorem five19020 : run (FastGram.check) 19020 4 = true := by decide +kernel
private theorem five19024 : run (FastGram.check) 19024 4 = true := by decide +kernel
private theorem five19028 : run (FastGram.check) 19028 4 = true := by decide +kernel
private theorem five19032 : run (FastGram.check) 19032 4 = true := by decide +kernel
private theorem five19036 : run (FastGram.check) 19036 4 = true := by decide +kernel
private theorem five19040 : run (FastGram.check) 19040 4 = true := by decide +kernel
private theorem five19044 : run (FastGram.check) 19044 4 = true := by decide +kernel
private theorem five19048 : run (FastGram.check) 19048 4 = true := by decide +kernel
private theorem five19052 : run (FastGram.check) 19052 4 = true := by decide +kernel
private theorem five19056 : run (FastGram.check) 19056 4 = true := by decide +kernel
private theorem five19060 : run (FastGram.check) 19060 4 = true := by decide +kernel
private theorem five19064 : run (FastGram.check) 19064 4 = true := by decide +kernel
private theorem five19068 : run (FastGram.check) 19068 4 = true := by decide +kernel
private theorem five19072 : run (FastGram.check) 19072 4 = true := by decide +kernel
private theorem five19076 : run (FastGram.check) 19076 4 = true := by decide +kernel
private theorem five19080 : run (FastGram.check) 19080 4 = true := by decide +kernel
private theorem five19084 : run (FastGram.check) 19084 4 = true := by decide +kernel
private theorem five19088 : run (FastGram.check) 19088 4 = true := by decide +kernel
private theorem five19092 : run (FastGram.check) 19092 4 = true := by decide +kernel
private theorem five19096 : run (FastGram.check) 19096 4 = true := by decide +kernel
private theorem five19100 : run (FastGram.check) 19100 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 19008 19104 := by
  intro i lo hi
  rw [← FastGram.check_eq]
  exact ((join (join (join (join (sound five19008) (join (sound five19012) (sound five19016))) (join (sound five19020) (join (sound five19024) (sound five19028)))) (join (join (sound five19032) (join (sound five19036) (sound five19040))) (join (sound five19044) (join (sound five19048) (sound five19052))))) (join (join (join (sound five19056) (join (sound five19060) (sound five19064))) (join (sound five19068) (join (sound five19072) (sound five19076)))) (join (join (sound five19080) (join (sound five19084) (sound five19088))) (join (sound five19092) (join (sound five19096) (sound five19100)))))) : Span (FastGram.check) 19008 19104) i lo hi
end TuranK4Minus.ShapeChecks7.B198
