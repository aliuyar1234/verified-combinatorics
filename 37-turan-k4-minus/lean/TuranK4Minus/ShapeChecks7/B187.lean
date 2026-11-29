import TuranK4Minus.FastGram
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B187
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five17952 : run (FastGram.check) 17952 4 = true := by decide +kernel
private theorem five17956 : run (FastGram.check) 17956 4 = true := by decide +kernel
private theorem five17960 : run (FastGram.check) 17960 4 = true := by decide +kernel
private theorem five17964 : run (FastGram.check) 17964 4 = true := by decide +kernel
private theorem five17968 : run (FastGram.check) 17968 4 = true := by decide +kernel
private theorem five17972 : run (FastGram.check) 17972 4 = true := by decide +kernel
private theorem five17976 : run (FastGram.check) 17976 4 = true := by decide +kernel
private theorem five17980 : run (FastGram.check) 17980 4 = true := by decide +kernel
private theorem five17984 : run (FastGram.check) 17984 4 = true := by decide +kernel
private theorem five17988 : run (FastGram.check) 17988 4 = true := by decide +kernel
private theorem five17992 : run (FastGram.check) 17992 4 = true := by decide +kernel
private theorem five17996 : run (FastGram.check) 17996 4 = true := by decide +kernel
private theorem five18000 : run (FastGram.check) 18000 4 = true := by decide +kernel
private theorem five18004 : run (FastGram.check) 18004 4 = true := by decide +kernel
private theorem five18008 : run (FastGram.check) 18008 4 = true := by decide +kernel
private theorem five18012 : run (FastGram.check) 18012 4 = true := by decide +kernel
private theorem five18016 : run (FastGram.check) 18016 4 = true := by decide +kernel
private theorem five18020 : run (FastGram.check) 18020 4 = true := by decide +kernel
private theorem five18024 : run (FastGram.check) 18024 4 = true := by decide +kernel
private theorem five18028 : run (FastGram.check) 18028 4 = true := by decide +kernel
private theorem five18032 : run (FastGram.check) 18032 4 = true := by decide +kernel
private theorem five18036 : run (FastGram.check) 18036 4 = true := by decide +kernel
private theorem five18040 : run (FastGram.check) 18040 4 = true := by decide +kernel
private theorem five18044 : run (FastGram.check) 18044 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 17952 18048 := by
  intro i lo hi
  rw [← FastGram.check_eq]
  exact ((join (join (join (join (sound five17952) (join (sound five17956) (sound five17960))) (join (sound five17964) (join (sound five17968) (sound five17972)))) (join (join (sound five17976) (join (sound five17980) (sound five17984))) (join (sound five17988) (join (sound five17992) (sound five17996))))) (join (join (join (sound five18000) (join (sound five18004) (sound five18008))) (join (sound five18012) (join (sound five18016) (sound five18020)))) (join (join (sound five18024) (join (sound five18028) (sound five18032))) (join (sound five18036) (join (sound five18040) (sound five18044)))))) : Span (FastGram.check) 17952 18048) i lo hi
end TuranK4Minus.ShapeChecks7.B187
