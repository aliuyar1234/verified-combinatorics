import TuranK4Minus.FastGram
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B229
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five21984 : run (FastGram.check) 21984 4 = true := by decide +kernel
private theorem five21988 : run (FastGram.check) 21988 4 = true := by decide +kernel
private theorem five21992 : run (FastGram.check) 21992 4 = true := by decide +kernel
private theorem five21996 : run (FastGram.check) 21996 4 = true := by decide +kernel
private theorem five22000 : run (FastGram.check) 22000 4 = true := by decide +kernel
private theorem five22004 : run (FastGram.check) 22004 4 = true := by decide +kernel
private theorem five22008 : run (FastGram.check) 22008 4 = true := by decide +kernel
private theorem five22012 : run (FastGram.check) 22012 4 = true := by decide +kernel
private theorem five22016 : run (FastGram.check) 22016 4 = true := by decide +kernel
private theorem five22020 : run (FastGram.check) 22020 4 = true := by decide +kernel
private theorem five22024 : run (FastGram.check) 22024 4 = true := by decide +kernel
private theorem five22028 : run (FastGram.check) 22028 4 = true := by decide +kernel
private theorem five22032 : run (FastGram.check) 22032 4 = true := by decide +kernel
private theorem five22036 : run (FastGram.check) 22036 4 = true := by decide +kernel
private theorem five22040 : run (FastGram.check) 22040 4 = true := by decide +kernel
private theorem five22044 : run (FastGram.check) 22044 4 = true := by decide +kernel
private theorem five22048 : run (FastGram.check) 22048 4 = true := by decide +kernel
private theorem five22052 : run (FastGram.check) 22052 4 = true := by decide +kernel
private theorem five22056 : run (FastGram.check) 22056 4 = true := by decide +kernel
private theorem five22060 : run (FastGram.check) 22060 4 = true := by decide +kernel
private theorem five22064 : run (FastGram.check) 22064 4 = true := by decide +kernel
private theorem five22068 : run (FastGram.check) 22068 4 = true := by decide +kernel
private theorem five22072 : run (FastGram.check) 22072 4 = true := by decide +kernel
private theorem five22076 : run (FastGram.check) 22076 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 21984 22080 := by
  intro i lo hi
  rw [← FastGram.check_eq]
  exact ((join (join (join (join (sound five21984) (join (sound five21988) (sound five21992))) (join (sound five21996) (join (sound five22000) (sound five22004)))) (join (join (sound five22008) (join (sound five22012) (sound five22016))) (join (sound five22020) (join (sound five22024) (sound five22028))))) (join (join (join (sound five22032) (join (sound five22036) (sound five22040))) (join (sound five22044) (join (sound five22048) (sound five22052)))) (join (join (sound five22056) (join (sound five22060) (sound five22064))) (join (sound five22068) (join (sound five22072) (sound five22076)))))) : Span (FastGram.check) 21984 22080) i lo hi
end TuranK4Minus.ShapeChecks7.B229
