import TuranK4Minus.FastFive
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B31
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five2976 : run (FastFive.check .five) 2976 4 = true := by decide +kernel
private theorem five2980 : run (FastFive.check .five) 2980 4 = true := by decide +kernel
private theorem five2984 : run (FastFive.check .five) 2984 4 = true := by decide +kernel
private theorem five2988 : run (FastFive.check .five) 2988 4 = true := by decide +kernel
private theorem five2992 : run (FastFive.check .five) 2992 4 = true := by decide +kernel
private theorem five2996 : run (FastFive.check .five) 2996 4 = true := by decide +kernel
private theorem five3000 : run (FastFive.check .five) 3000 4 = true := by decide +kernel
private theorem five3004 : run (FastFive.check .five) 3004 4 = true := by decide +kernel
private theorem five3008 : run (FastFive.check .five) 3008 4 = true := by decide +kernel
private theorem five3012 : run (FastFive.check .five) 3012 4 = true := by decide +kernel
private theorem five3016 : run (FastFive.check .five) 3016 4 = true := by decide +kernel
private theorem five3020 : run (FastFive.check .five) 3020 4 = true := by decide +kernel
private theorem five3024 : run (FastFive.check .five) 3024 4 = true := by decide +kernel
private theorem five3028 : run (FastFive.check .five) 3028 4 = true := by decide +kernel
private theorem five3032 : run (FastFive.check .five) 3032 4 = true := by decide +kernel
private theorem five3036 : run (FastFive.check .five) 3036 4 = true := by decide +kernel
private theorem five3040 : run (FastFive.check .five) 3040 4 = true := by decide +kernel
private theorem five3044 : run (FastFive.check .five) 3044 4 = true := by decide +kernel
private theorem five3048 : run (FastFive.check .five) 3048 4 = true := by decide +kernel
private theorem five3052 : run (FastFive.check .five) 3052 4 = true := by decide +kernel
private theorem five3056 : run (FastFive.check .five) 3056 4 = true := by decide +kernel
private theorem five3060 : run (FastFive.check .five) 3060 4 = true := by decide +kernel
private theorem five3064 : run (FastFive.check .five) 3064 4 = true := by decide +kernel
private theorem five3068 : run (FastFive.check .five) 3068 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 2976 3072 := by
  intro i lo hi
  rw [← FastFive.check_eq]
  exact ((join (join (join (join (sound five2976) (join (sound five2980) (sound five2984))) (join (sound five2988) (join (sound five2992) (sound five2996)))) (join (join (sound five3000) (join (sound five3004) (sound five3008))) (join (sound five3012) (join (sound five3016) (sound five3020))))) (join (join (join (sound five3024) (join (sound five3028) (sound five3032))) (join (sound five3036) (join (sound five3040) (sound five3044)))) (join (join (sound five3048) (join (sound five3052) (sound five3056))) (join (sound five3060) (join (sound five3064) (sound five3068)))))) : Span (FastFive.check .five) 2976 3072) i lo hi
end TuranK4Minus.ShapeChecks7.B31
