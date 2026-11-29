import TuranK4Minus.FastGram
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B176
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five16896 : run (FastGram.check) 16896 4 = true := by decide +kernel
private theorem five16900 : run (FastGram.check) 16900 4 = true := by decide +kernel
private theorem five16904 : run (FastGram.check) 16904 4 = true := by decide +kernel
private theorem five16908 : run (FastGram.check) 16908 4 = true := by decide +kernel
private theorem five16912 : run (FastGram.check) 16912 4 = true := by decide +kernel
private theorem five16916 : run (FastGram.check) 16916 4 = true := by decide +kernel
private theorem five16920 : run (FastGram.check) 16920 4 = true := by decide +kernel
private theorem five16924 : run (FastGram.check) 16924 4 = true := by decide +kernel
private theorem five16928 : run (FastGram.check) 16928 4 = true := by decide +kernel
private theorem five16932 : run (FastGram.check) 16932 4 = true := by decide +kernel
private theorem five16936 : run (FastGram.check) 16936 4 = true := by decide +kernel
private theorem five16940 : run (FastGram.check) 16940 4 = true := by decide +kernel
private theorem five16944 : run (FastGram.check) 16944 4 = true := by decide +kernel
private theorem five16948 : run (FastGram.check) 16948 4 = true := by decide +kernel
private theorem five16952 : run (FastGram.check) 16952 4 = true := by decide +kernel
private theorem five16956 : run (FastGram.check) 16956 4 = true := by decide +kernel
private theorem five16960 : run (FastGram.check) 16960 4 = true := by decide +kernel
private theorem five16964 : run (FastGram.check) 16964 4 = true := by decide +kernel
private theorem five16968 : run (FastGram.check) 16968 4 = true := by decide +kernel
private theorem five16972 : run (FastGram.check) 16972 4 = true := by decide +kernel
private theorem five16976 : run (FastGram.check) 16976 4 = true := by decide +kernel
private theorem five16980 : run (FastGram.check) 16980 4 = true := by decide +kernel
private theorem five16984 : run (FastGram.check) 16984 4 = true := by decide +kernel
private theorem five16988 : run (FastGram.check) 16988 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 16896 16992 := by
  intro i lo hi
  rw [← FastGram.check_eq]
  exact ((join (join (join (join (sound five16896) (join (sound five16900) (sound five16904))) (join (sound five16908) (join (sound five16912) (sound five16916)))) (join (join (sound five16920) (join (sound five16924) (sound five16928))) (join (sound five16932) (join (sound five16936) (sound five16940))))) (join (join (join (sound five16944) (join (sound five16948) (sound five16952))) (join (sound five16956) (join (sound five16960) (sound five16964)))) (join (join (sound five16968) (join (sound five16972) (sound five16976))) (join (sound five16980) (join (sound five16984) (sound five16988)))))) : Span (FastGram.check) 16896 16992) i lo hi
end TuranK4Minus.ShapeChecks7.B176
