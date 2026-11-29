import TuranK4Minus.FastGram
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B197
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five18912 : run (FastGram.check) 18912 4 = true := by decide +kernel
private theorem five18916 : run (FastGram.check) 18916 4 = true := by decide +kernel
private theorem five18920 : run (FastGram.check) 18920 4 = true := by decide +kernel
private theorem five18924 : run (FastGram.check) 18924 4 = true := by decide +kernel
private theorem five18928 : run (FastGram.check) 18928 4 = true := by decide +kernel
private theorem five18932 : run (FastGram.check) 18932 4 = true := by decide +kernel
private theorem five18936 : run (FastGram.check) 18936 4 = true := by decide +kernel
private theorem five18940 : run (FastGram.check) 18940 4 = true := by decide +kernel
private theorem five18944 : run (FastGram.check) 18944 4 = true := by decide +kernel
private theorem five18948 : run (FastGram.check) 18948 4 = true := by decide +kernel
private theorem five18952 : run (FastGram.check) 18952 4 = true := by decide +kernel
private theorem five18956 : run (FastGram.check) 18956 4 = true := by decide +kernel
private theorem five18960 : run (FastGram.check) 18960 4 = true := by decide +kernel
private theorem five18964 : run (FastGram.check) 18964 4 = true := by decide +kernel
private theorem five18968 : run (FastGram.check) 18968 4 = true := by decide +kernel
private theorem five18972 : run (FastGram.check) 18972 4 = true := by decide +kernel
private theorem five18976 : run (FastGram.check) 18976 4 = true := by decide +kernel
private theorem five18980 : run (FastGram.check) 18980 4 = true := by decide +kernel
private theorem five18984 : run (FastGram.check) 18984 4 = true := by decide +kernel
private theorem five18988 : run (FastGram.check) 18988 4 = true := by decide +kernel
private theorem five18992 : run (FastGram.check) 18992 4 = true := by decide +kernel
private theorem five18996 : run (FastGram.check) 18996 4 = true := by decide +kernel
private theorem five19000 : run (FastGram.check) 19000 4 = true := by decide +kernel
private theorem five19004 : run (FastGram.check) 19004 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 18912 19008 := by
  intro i lo hi
  rw [← FastGram.check_eq]
  exact ((join (join (join (join (sound five18912) (join (sound five18916) (sound five18920))) (join (sound five18924) (join (sound five18928) (sound five18932)))) (join (join (sound five18936) (join (sound five18940) (sound five18944))) (join (sound five18948) (join (sound five18952) (sound five18956))))) (join (join (join (sound five18960) (join (sound five18964) (sound five18968))) (join (sound five18972) (join (sound five18976) (sound five18980)))) (join (join (sound five18984) (join (sound five18988) (sound five18992))) (join (sound five18996) (join (sound five19000) (sound five19004)))))) : Span (FastGram.check) 18912 19008) i lo hi
end TuranK4Minus.ShapeChecks7.B197
