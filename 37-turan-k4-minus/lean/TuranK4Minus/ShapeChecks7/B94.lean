import TuranK4Minus.FastFive
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B94
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five9024 : run (FastFive.check .five) 9024 4 = true := by decide +kernel
private theorem five9028 : run (FastFive.check .five) 9028 4 = true := by decide +kernel
private theorem five9032 : run (FastFive.check .five) 9032 4 = true := by decide +kernel
private theorem five9036 : run (FastFive.check .five) 9036 4 = true := by decide +kernel
private theorem five9040 : run (FastFive.check .five) 9040 4 = true := by decide +kernel
private theorem five9044 : run (FastFive.check .five) 9044 4 = true := by decide +kernel
private theorem five9048 : run (FastFive.check .five) 9048 4 = true := by decide +kernel
private theorem five9052 : run (FastFive.check .five) 9052 4 = true := by decide +kernel
private theorem five9056 : run (FastFive.check .five) 9056 4 = true := by decide +kernel
private theorem five9060 : run (FastFive.check .five) 9060 4 = true := by decide +kernel
private theorem five9064 : run (FastFive.check .five) 9064 4 = true := by decide +kernel
private theorem five9068 : run (FastFive.check .five) 9068 4 = true := by decide +kernel
private theorem five9072 : run (FastFive.check .five) 9072 4 = true := by decide +kernel
private theorem five9076 : run (FastFive.check .five) 9076 4 = true := by decide +kernel
private theorem five9080 : run (FastFive.check .five) 9080 4 = true := by decide +kernel
private theorem five9084 : run (FastFive.check .five) 9084 4 = true := by decide +kernel
private theorem five9088 : run (FastFive.check .five) 9088 4 = true := by decide +kernel
private theorem five9092 : run (FastFive.check .five) 9092 4 = true := by decide +kernel
private theorem five9096 : run (FastFive.check .five) 9096 4 = true := by decide +kernel
private theorem five9100 : run (FastFive.check .five) 9100 4 = true := by decide +kernel
private theorem five9104 : run (FastFive.check .five) 9104 4 = true := by decide +kernel
private theorem five9108 : run (FastFive.check .five) 9108 4 = true := by decide +kernel
private theorem five9112 : run (FastFive.check .five) 9112 4 = true := by decide +kernel
private theorem five9116 : run (FastFive.check .five) 9116 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 9024 9120 := by
  intro i lo hi
  rw [← FastFive.check_eq]
  exact ((join (join (join (join (sound five9024) (join (sound five9028) (sound five9032))) (join (sound five9036) (join (sound five9040) (sound five9044)))) (join (join (sound five9048) (join (sound five9052) (sound five9056))) (join (sound five9060) (join (sound five9064) (sound five9068))))) (join (join (join (sound five9072) (join (sound five9076) (sound five9080))) (join (sound five9084) (join (sound five9088) (sound five9092)))) (join (join (sound five9096) (join (sound five9100) (sound five9104))) (join (sound five9108) (join (sound five9112) (sound five9116)))))) : Span (FastFive.check .five) 9024 9120) i lo hi
end TuranK4Minus.ShapeChecks7.B94
