import TuranK4Minus.FastFive
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B93
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five8928 : run (FastFive.check .five) 8928 4 = true := by decide +kernel
private theorem five8932 : run (FastFive.check .five) 8932 4 = true := by decide +kernel
private theorem five8936 : run (FastFive.check .five) 8936 4 = true := by decide +kernel
private theorem five8940 : run (FastFive.check .five) 8940 4 = true := by decide +kernel
private theorem five8944 : run (FastFive.check .five) 8944 4 = true := by decide +kernel
private theorem five8948 : run (FastFive.check .five) 8948 4 = true := by decide +kernel
private theorem five8952 : run (FastFive.check .five) 8952 4 = true := by decide +kernel
private theorem five8956 : run (FastFive.check .five) 8956 4 = true := by decide +kernel
private theorem five8960 : run (FastFive.check .five) 8960 4 = true := by decide +kernel
private theorem five8964 : run (FastFive.check .five) 8964 4 = true := by decide +kernel
private theorem five8968 : run (FastFive.check .five) 8968 4 = true := by decide +kernel
private theorem five8972 : run (FastFive.check .five) 8972 4 = true := by decide +kernel
private theorem five8976 : run (FastFive.check .five) 8976 4 = true := by decide +kernel
private theorem five8980 : run (FastFive.check .five) 8980 4 = true := by decide +kernel
private theorem five8984 : run (FastFive.check .five) 8984 4 = true := by decide +kernel
private theorem five8988 : run (FastFive.check .five) 8988 4 = true := by decide +kernel
private theorem five8992 : run (FastFive.check .five) 8992 4 = true := by decide +kernel
private theorem five8996 : run (FastFive.check .five) 8996 4 = true := by decide +kernel
private theorem five9000 : run (FastFive.check .five) 9000 4 = true := by decide +kernel
private theorem five9004 : run (FastFive.check .five) 9004 4 = true := by decide +kernel
private theorem five9008 : run (FastFive.check .five) 9008 4 = true := by decide +kernel
private theorem five9012 : run (FastFive.check .five) 9012 4 = true := by decide +kernel
private theorem five9016 : run (FastFive.check .five) 9016 4 = true := by decide +kernel
private theorem five9020 : run (FastFive.check .five) 9020 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 8928 9024 := by
  intro i lo hi
  rw [← FastFive.check_eq]
  exact ((join (join (join (join (sound five8928) (join (sound five8932) (sound five8936))) (join (sound five8940) (join (sound five8944) (sound five8948)))) (join (join (sound five8952) (join (sound five8956) (sound five8960))) (join (sound five8964) (join (sound five8968) (sound five8972))))) (join (join (join (sound five8976) (join (sound five8980) (sound five8984))) (join (sound five8988) (join (sound five8992) (sound five8996)))) (join (join (sound five9000) (join (sound five9004) (sound five9008))) (join (sound five9012) (join (sound five9016) (sound five9020)))))) : Span (FastFive.check .five) 8928 9024) i lo hi
end TuranK4Minus.ShapeChecks7.B93
