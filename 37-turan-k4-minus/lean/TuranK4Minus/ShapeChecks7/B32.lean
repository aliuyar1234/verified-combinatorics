import TuranK4Minus.FastFive
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B32
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five3072 : run (FastFive.check .five) 3072 4 = true := by decide +kernel
private theorem five3076 : run (FastFive.check .five) 3076 4 = true := by decide +kernel
private theorem five3080 : run (FastFive.check .five) 3080 4 = true := by decide +kernel
private theorem five3084 : run (FastFive.check .five) 3084 4 = true := by decide +kernel
private theorem five3088 : run (FastFive.check .five) 3088 4 = true := by decide +kernel
private theorem five3092 : run (FastFive.check .five) 3092 4 = true := by decide +kernel
private theorem five3096 : run (FastFive.check .five) 3096 4 = true := by decide +kernel
private theorem five3100 : run (FastFive.check .five) 3100 4 = true := by decide +kernel
private theorem five3104 : run (FastFive.check .five) 3104 4 = true := by decide +kernel
private theorem five3108 : run (FastFive.check .five) 3108 4 = true := by decide +kernel
private theorem five3112 : run (FastFive.check .five) 3112 4 = true := by decide +kernel
private theorem five3116 : run (FastFive.check .five) 3116 4 = true := by decide +kernel
private theorem five3120 : run (FastFive.check .five) 3120 4 = true := by decide +kernel
private theorem five3124 : run (FastFive.check .five) 3124 4 = true := by decide +kernel
private theorem five3128 : run (FastFive.check .five) 3128 4 = true := by decide +kernel
private theorem five3132 : run (FastFive.check .five) 3132 4 = true := by decide +kernel
private theorem five3136 : run (FastFive.check .five) 3136 4 = true := by decide +kernel
private theorem five3140 : run (FastFive.check .five) 3140 4 = true := by decide +kernel
private theorem five3144 : run (FastFive.check .five) 3144 4 = true := by decide +kernel
private theorem five3148 : run (FastFive.check .five) 3148 4 = true := by decide +kernel
private theorem five3152 : run (FastFive.check .five) 3152 4 = true := by decide +kernel
private theorem five3156 : run (FastFive.check .five) 3156 4 = true := by decide +kernel
private theorem five3160 : run (FastFive.check .five) 3160 4 = true := by decide +kernel
private theorem five3164 : run (FastFive.check .five) 3164 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 3072 3168 := by
  intro i lo hi
  rw [← FastFive.check_eq]
  exact ((join (join (join (join (sound five3072) (join (sound five3076) (sound five3080))) (join (sound five3084) (join (sound five3088) (sound five3092)))) (join (join (sound five3096) (join (sound five3100) (sound five3104))) (join (sound five3108) (join (sound five3112) (sound five3116))))) (join (join (join (sound five3120) (join (sound five3124) (sound five3128))) (join (sound five3132) (join (sound five3136) (sound five3140)))) (join (join (sound five3144) (join (sound five3148) (sound five3152))) (join (sound five3156) (join (sound five3160) (sound five3164)))))) : Span (FastFive.check .five) 3072 3168) i lo hi
end TuranK4Minus.ShapeChecks7.B32
