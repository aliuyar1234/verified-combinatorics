import TuranK4Minus.FastGram
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B125
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five12000 : run (FastGram.check) 12000 4 = true := by decide +kernel
private theorem five12004 : run (FastGram.check) 12004 4 = true := by decide +kernel
private theorem five12008 : run (FastGram.check) 12008 4 = true := by decide +kernel
private theorem five12012 : run (FastGram.check) 12012 4 = true := by decide +kernel
private theorem five12016 : run (FastGram.check) 12016 4 = true := by decide +kernel
private theorem five12020 : run (FastGram.check) 12020 4 = true := by decide +kernel
private theorem five12024 : run (FastGram.check) 12024 4 = true := by decide +kernel
private theorem five12028 : run (FastGram.check) 12028 4 = true := by decide +kernel
private theorem five12032 : run (FastGram.check) 12032 4 = true := by decide +kernel
private theorem five12036 : run (FastGram.check) 12036 4 = true := by decide +kernel
private theorem five12040 : run (FastGram.check) 12040 4 = true := by decide +kernel
private theorem five12044 : run (FastGram.check) 12044 4 = true := by decide +kernel
private theorem five12048 : run (FastGram.check) 12048 4 = true := by decide +kernel
private theorem five12052 : run (FastGram.check) 12052 4 = true := by decide +kernel
private theorem five12056 : run (FastGram.check) 12056 4 = true := by decide +kernel
private theorem five12060 : run (FastGram.check) 12060 4 = true := by decide +kernel
private theorem five12064 : run (FastGram.check) 12064 4 = true := by decide +kernel
private theorem five12068 : run (FastGram.check) 12068 4 = true := by decide +kernel
private theorem five12072 : run (FastGram.check) 12072 4 = true := by decide +kernel
private theorem five12076 : run (FastGram.check) 12076 4 = true := by decide +kernel
private theorem five12080 : run (FastGram.check) 12080 4 = true := by decide +kernel
private theorem five12084 : run (FastGram.check) 12084 4 = true := by decide +kernel
private theorem five12088 : run (FastGram.check) 12088 4 = true := by decide +kernel
private theorem five12092 : run (FastGram.check) 12092 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 12000 12096 := by
  intro i lo hi
  rw [← FastGram.check_eq]
  exact ((join (join (join (join (sound five12000) (join (sound five12004) (sound five12008))) (join (sound five12012) (join (sound five12016) (sound five12020)))) (join (join (sound five12024) (join (sound five12028) (sound five12032))) (join (sound five12036) (join (sound five12040) (sound five12044))))) (join (join (join (sound five12048) (join (sound five12052) (sound five12056))) (join (sound five12060) (join (sound five12064) (sound five12068)))) (join (join (sound five12072) (join (sound five12076) (sound five12080))) (join (sound five12084) (join (sound five12088) (sound five12092)))))) : Span (FastGram.check) 12000 12096) i lo hi
end TuranK4Minus.ShapeChecks7.B125
