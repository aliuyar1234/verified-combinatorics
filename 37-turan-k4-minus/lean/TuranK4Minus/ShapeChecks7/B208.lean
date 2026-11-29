import TuranK4Minus.FastGram
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B208
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five19968 : run (FastGram.check) 19968 4 = true := by decide +kernel
private theorem five19972 : run (FastGram.check) 19972 4 = true := by decide +kernel
private theorem five19976 : run (FastGram.check) 19976 4 = true := by decide +kernel
private theorem five19980 : run (FastGram.check) 19980 4 = true := by decide +kernel
private theorem five19984 : run (FastGram.check) 19984 4 = true := by decide +kernel
private theorem five19988 : run (FastGram.check) 19988 4 = true := by decide +kernel
private theorem five19992 : run (FastGram.check) 19992 4 = true := by decide +kernel
private theorem five19996 : run (FastGram.check) 19996 4 = true := by decide +kernel
private theorem five20000 : run (FastGram.check) 20000 4 = true := by decide +kernel
private theorem five20004 : run (FastGram.check) 20004 4 = true := by decide +kernel
private theorem five20008 : run (FastGram.check) 20008 4 = true := by decide +kernel
private theorem five20012 : run (FastGram.check) 20012 4 = true := by decide +kernel
private theorem five20016 : run (FastGram.check) 20016 4 = true := by decide +kernel
private theorem five20020 : run (FastGram.check) 20020 4 = true := by decide +kernel
private theorem five20024 : run (FastGram.check) 20024 4 = true := by decide +kernel
private theorem five20028 : run (FastGram.check) 20028 4 = true := by decide +kernel
private theorem five20032 : run (FastGram.check) 20032 4 = true := by decide +kernel
private theorem five20036 : run (FastGram.check) 20036 4 = true := by decide +kernel
private theorem five20040 : run (FastGram.check) 20040 4 = true := by decide +kernel
private theorem five20044 : run (FastGram.check) 20044 4 = true := by decide +kernel
private theorem five20048 : run (FastGram.check) 20048 4 = true := by decide +kernel
private theorem five20052 : run (FastGram.check) 20052 4 = true := by decide +kernel
private theorem five20056 : run (FastGram.check) 20056 4 = true := by decide +kernel
private theorem five20060 : run (FastGram.check) 20060 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 19968 20064 := by
  intro i lo hi
  rw [← FastGram.check_eq]
  exact ((join (join (join (join (sound five19968) (join (sound five19972) (sound five19976))) (join (sound five19980) (join (sound five19984) (sound five19988)))) (join (join (sound five19992) (join (sound five19996) (sound five20000))) (join (sound five20004) (join (sound five20008) (sound five20012))))) (join (join (join (sound five20016) (join (sound five20020) (sound five20024))) (join (sound five20028) (join (sound five20032) (sound five20036)))) (join (join (sound five20040) (join (sound five20044) (sound five20048))) (join (sound five20052) (join (sound five20056) (sound five20060)))))) : Span (FastGram.check) 19968 20064) i lo hi
end TuranK4Minus.ShapeChecks7.B208
