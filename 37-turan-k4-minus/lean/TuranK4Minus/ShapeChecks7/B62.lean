import TuranK4Minus.FastFive
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B62
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five5952 : run (FastFive.check .five) 5952 4 = true := by decide +kernel
private theorem five5956 : run (FastFive.check .five) 5956 4 = true := by decide +kernel
private theorem five5960 : run (FastFive.check .five) 5960 4 = true := by decide +kernel
private theorem five5964 : run (FastFive.check .five) 5964 4 = true := by decide +kernel
private theorem five5968 : run (FastFive.check .five) 5968 4 = true := by decide +kernel
private theorem five5972 : run (FastFive.check .five) 5972 4 = true := by decide +kernel
private theorem five5976 : run (FastFive.check .five) 5976 4 = true := by decide +kernel
private theorem five5980 : run (FastFive.check .five) 5980 4 = true := by decide +kernel
private theorem five5984 : run (FastFive.check .five) 5984 4 = true := by decide +kernel
private theorem five5988 : run (FastFive.check .five) 5988 4 = true := by decide +kernel
private theorem five5992 : run (FastFive.check .five) 5992 4 = true := by decide +kernel
private theorem five5996 : run (FastFive.check .five) 5996 4 = true := by decide +kernel
private theorem five6000 : run (FastFive.check .five) 6000 4 = true := by decide +kernel
private theorem five6004 : run (FastFive.check .five) 6004 4 = true := by decide +kernel
private theorem five6008 : run (FastFive.check .five) 6008 4 = true := by decide +kernel
private theorem five6012 : run (FastFive.check .five) 6012 4 = true := by decide +kernel
private theorem five6016 : run (FastFive.check .five) 6016 4 = true := by decide +kernel
private theorem five6020 : run (FastFive.check .five) 6020 4 = true := by decide +kernel
private theorem five6024 : run (FastFive.check .five) 6024 4 = true := by decide +kernel
private theorem five6028 : run (FastFive.check .five) 6028 4 = true := by decide +kernel
private theorem five6032 : run (FastFive.check .five) 6032 4 = true := by decide +kernel
private theorem five6036 : run (FastFive.check .five) 6036 4 = true := by decide +kernel
private theorem five6040 : run (FastFive.check .five) 6040 4 = true := by decide +kernel
private theorem five6044 : run (FastFive.check .five) 6044 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 5952 6048 := by
  intro i lo hi
  rw [← FastFive.check_eq]
  exact ((join (join (join (join (sound five5952) (join (sound five5956) (sound five5960))) (join (sound five5964) (join (sound five5968) (sound five5972)))) (join (join (sound five5976) (join (sound five5980) (sound five5984))) (join (sound five5988) (join (sound five5992) (sound five5996))))) (join (join (join (sound five6000) (join (sound five6004) (sound five6008))) (join (sound five6012) (join (sound five6016) (sound five6020)))) (join (join (sound five6024) (join (sound five6028) (sound five6032))) (join (sound five6036) (join (sound five6040) (sound five6044)))))) : Span (FastFive.check .five) 5952 6048) i lo hi
end TuranK4Minus.ShapeChecks7.B62
