import TuranK4Minus.FastGram
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B219
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five21024 : run (FastGram.check) 21024 4 = true := by decide +kernel
private theorem five21028 : run (FastGram.check) 21028 4 = true := by decide +kernel
private theorem five21032 : run (FastGram.check) 21032 4 = true := by decide +kernel
private theorem five21036 : run (FastGram.check) 21036 4 = true := by decide +kernel
private theorem five21040 : run (FastGram.check) 21040 4 = true := by decide +kernel
private theorem five21044 : run (FastGram.check) 21044 4 = true := by decide +kernel
private theorem five21048 : run (FastGram.check) 21048 4 = true := by decide +kernel
private theorem five21052 : run (FastGram.check) 21052 4 = true := by decide +kernel
private theorem five21056 : run (FastGram.check) 21056 4 = true := by decide +kernel
private theorem five21060 : run (FastGram.check) 21060 4 = true := by decide +kernel
private theorem five21064 : run (FastGram.check) 21064 4 = true := by decide +kernel
private theorem five21068 : run (FastGram.check) 21068 4 = true := by decide +kernel
private theorem five21072 : run (FastGram.check) 21072 4 = true := by decide +kernel
private theorem five21076 : run (FastGram.check) 21076 4 = true := by decide +kernel
private theorem five21080 : run (FastGram.check) 21080 4 = true := by decide +kernel
private theorem five21084 : run (FastGram.check) 21084 4 = true := by decide +kernel
private theorem five21088 : run (FastGram.check) 21088 4 = true := by decide +kernel
private theorem five21092 : run (FastGram.check) 21092 4 = true := by decide +kernel
private theorem five21096 : run (FastGram.check) 21096 4 = true := by decide +kernel
private theorem five21100 : run (FastGram.check) 21100 4 = true := by decide +kernel
private theorem five21104 : run (FastGram.check) 21104 4 = true := by decide +kernel
private theorem five21108 : run (FastGram.check) 21108 4 = true := by decide +kernel
private theorem five21112 : run (FastGram.check) 21112 4 = true := by decide +kernel
private theorem five21116 : run (FastGram.check) 21116 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 21024 21120 := by
  intro i lo hi
  rw [← FastGram.check_eq]
  exact ((join (join (join (join (sound five21024) (join (sound five21028) (sound five21032))) (join (sound five21036) (join (sound five21040) (sound five21044)))) (join (join (sound five21048) (join (sound five21052) (sound five21056))) (join (sound five21060) (join (sound five21064) (sound five21068))))) (join (join (join (sound five21072) (join (sound five21076) (sound five21080))) (join (sound five21084) (join (sound five21088) (sound five21092)))) (join (join (sound five21096) (join (sound five21100) (sound five21104))) (join (sound five21108) (join (sound five21112) (sound five21116)))))) : Span (FastGram.check) 21024 21120) i lo hi
end TuranK4Minus.ShapeChecks7.B219
