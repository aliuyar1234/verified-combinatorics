import TuranK4Minus.FastGram
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B114
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five10944 : run (FastGram.check) 10944 4 = true := by decide +kernel
private theorem five10948 : run (FastGram.check) 10948 4 = true := by decide +kernel
private theorem five10952 : run (FastGram.check) 10952 4 = true := by decide +kernel
private theorem five10956 : run (FastGram.check) 10956 4 = true := by decide +kernel
private theorem five10960 : run (FastGram.check) 10960 4 = true := by decide +kernel
private theorem five10964 : run (FastGram.check) 10964 4 = true := by decide +kernel
private theorem five10968 : run (FastGram.check) 10968 4 = true := by decide +kernel
private theorem five10972 : run (FastGram.check) 10972 4 = true := by decide +kernel
private theorem five10976 : run (FastGram.check) 10976 4 = true := by decide +kernel
private theorem five10980 : run (FastGram.check) 10980 4 = true := by decide +kernel
private theorem five10984 : run (FastGram.check) 10984 4 = true := by decide +kernel
private theorem five10988 : run (FastGram.check) 10988 4 = true := by decide +kernel
private theorem five10992 : run (FastGram.check) 10992 4 = true := by decide +kernel
private theorem five10996 : run (FastGram.check) 10996 4 = true := by decide +kernel
private theorem five11000 : run (FastGram.check) 11000 4 = true := by decide +kernel
private theorem five11004 : run (FastGram.check) 11004 4 = true := by decide +kernel
private theorem five11008 : run (FastGram.check) 11008 4 = true := by decide +kernel
private theorem five11012 : run (FastGram.check) 11012 4 = true := by decide +kernel
private theorem five11016 : run (FastGram.check) 11016 4 = true := by decide +kernel
private theorem five11020 : run (FastGram.check) 11020 4 = true := by decide +kernel
private theorem five11024 : run (FastGram.check) 11024 4 = true := by decide +kernel
private theorem five11028 : run (FastGram.check) 11028 4 = true := by decide +kernel
private theorem five11032 : run (FastGram.check) 11032 4 = true := by decide +kernel
private theorem five11036 : run (FastGram.check) 11036 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 10944 11040 := by
  intro i lo hi
  rw [← FastGram.check_eq]
  exact ((join (join (join (join (sound five10944) (join (sound five10948) (sound five10952))) (join (sound five10956) (join (sound five10960) (sound five10964)))) (join (join (sound five10968) (join (sound five10972) (sound five10976))) (join (sound five10980) (join (sound five10984) (sound five10988))))) (join (join (join (sound five10992) (join (sound five10996) (sound five11000))) (join (sound five11004) (join (sound five11008) (sound five11012)))) (join (join (sound five11016) (join (sound five11020) (sound five11024))) (join (sound five11028) (join (sound five11032) (sound five11036)))))) : Span (FastGram.check) 10944 11040) i lo hi
end TuranK4Minus.ShapeChecks7.B114
