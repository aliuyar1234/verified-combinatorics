import TuranK4Minus.FastGram
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B156
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five14976 : run (FastGram.check) 14976 4 = true := by decide +kernel
private theorem five14980 : run (FastGram.check) 14980 4 = true := by decide +kernel
private theorem five14984 : run (FastGram.check) 14984 4 = true := by decide +kernel
private theorem five14988 : run (FastGram.check) 14988 4 = true := by decide +kernel
private theorem five14992 : run (FastGram.check) 14992 4 = true := by decide +kernel
private theorem five14996 : run (FastGram.check) 14996 4 = true := by decide +kernel
private theorem five15000 : run (FastGram.check) 15000 4 = true := by decide +kernel
private theorem five15004 : run (FastGram.check) 15004 4 = true := by decide +kernel
private theorem five15008 : run (FastGram.check) 15008 4 = true := by decide +kernel
private theorem five15012 : run (FastGram.check) 15012 4 = true := by decide +kernel
private theorem five15016 : run (FastGram.check) 15016 4 = true := by decide +kernel
private theorem five15020 : run (FastGram.check) 15020 4 = true := by decide +kernel
private theorem five15024 : run (FastGram.check) 15024 4 = true := by decide +kernel
private theorem five15028 : run (FastGram.check) 15028 4 = true := by decide +kernel
private theorem five15032 : run (FastGram.check) 15032 4 = true := by decide +kernel
private theorem five15036 : run (FastGram.check) 15036 4 = true := by decide +kernel
private theorem five15040 : run (FastGram.check) 15040 4 = true := by decide +kernel
private theorem five15044 : run (FastGram.check) 15044 4 = true := by decide +kernel
private theorem five15048 : run (FastGram.check) 15048 4 = true := by decide +kernel
private theorem five15052 : run (FastGram.check) 15052 4 = true := by decide +kernel
private theorem five15056 : run (FastGram.check) 15056 4 = true := by decide +kernel
private theorem five15060 : run (FastGram.check) 15060 4 = true := by decide +kernel
private theorem five15064 : run (FastGram.check) 15064 4 = true := by decide +kernel
private theorem five15068 : run (FastGram.check) 15068 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 14976 15072 := by
  intro i lo hi
  rw [← FastGram.check_eq]
  exact ((join (join (join (join (sound five14976) (join (sound five14980) (sound five14984))) (join (sound five14988) (join (sound five14992) (sound five14996)))) (join (join (sound five15000) (join (sound five15004) (sound five15008))) (join (sound five15012) (join (sound five15016) (sound five15020))))) (join (join (join (sound five15024) (join (sound five15028) (sound five15032))) (join (sound five15036) (join (sound five15040) (sound five15044)))) (join (join (sound five15048) (join (sound five15052) (sound five15056))) (join (sound five15060) (join (sound five15064) (sound five15068)))))) : Span (FastGram.check) 14976 15072) i lo hi
end TuranK4Minus.ShapeChecks7.B156
