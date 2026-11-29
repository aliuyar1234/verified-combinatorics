import TuranK4Minus.FastGram
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B146
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five14016 : run (FastGram.check) 14016 4 = true := by decide +kernel
private theorem five14020 : run (FastGram.check) 14020 4 = true := by decide +kernel
private theorem five14024 : run (FastGram.check) 14024 4 = true := by decide +kernel
private theorem five14028 : run (FastGram.check) 14028 4 = true := by decide +kernel
private theorem five14032 : run (FastGram.check) 14032 4 = true := by decide +kernel
private theorem five14036 : run (FastGram.check) 14036 4 = true := by decide +kernel
private theorem five14040 : run (FastGram.check) 14040 4 = true := by decide +kernel
private theorem five14044 : run (FastGram.check) 14044 4 = true := by decide +kernel
private theorem five14048 : run (FastGram.check) 14048 4 = true := by decide +kernel
private theorem five14052 : run (FastGram.check) 14052 4 = true := by decide +kernel
private theorem five14056 : run (FastGram.check) 14056 4 = true := by decide +kernel
private theorem five14060 : run (FastGram.check) 14060 4 = true := by decide +kernel
private theorem five14064 : run (FastGram.check) 14064 4 = true := by decide +kernel
private theorem five14068 : run (FastGram.check) 14068 4 = true := by decide +kernel
private theorem five14072 : run (FastGram.check) 14072 4 = true := by decide +kernel
private theorem five14076 : run (FastGram.check) 14076 4 = true := by decide +kernel
private theorem five14080 : run (FastGram.check) 14080 4 = true := by decide +kernel
private theorem five14084 : run (FastGram.check) 14084 4 = true := by decide +kernel
private theorem five14088 : run (FastGram.check) 14088 4 = true := by decide +kernel
private theorem five14092 : run (FastGram.check) 14092 4 = true := by decide +kernel
private theorem five14096 : run (FastGram.check) 14096 4 = true := by decide +kernel
private theorem five14100 : run (FastGram.check) 14100 4 = true := by decide +kernel
private theorem five14104 : run (FastGram.check) 14104 4 = true := by decide +kernel
private theorem five14108 : run (FastGram.check) 14108 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 14016 14112 := by
  intro i lo hi
  rw [← FastGram.check_eq]
  exact ((join (join (join (join (sound five14016) (join (sound five14020) (sound five14024))) (join (sound five14028) (join (sound five14032) (sound five14036)))) (join (join (sound five14040) (join (sound five14044) (sound five14048))) (join (sound five14052) (join (sound five14056) (sound five14060))))) (join (join (join (sound five14064) (join (sound five14068) (sound five14072))) (join (sound five14076) (join (sound five14080) (sound five14084)))) (join (join (sound five14088) (join (sound five14092) (sound five14096))) (join (sound five14100) (join (sound five14104) (sound five14108)))))) : Span (FastGram.check) 14016 14112) i lo hi
end TuranK4Minus.ShapeChecks7.B146
