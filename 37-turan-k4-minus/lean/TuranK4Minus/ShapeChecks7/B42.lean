import TuranK4Minus.FastFive
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B42
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five4032 : run (FastFive.check .five) 4032 4 = true := by decide +kernel
private theorem five4036 : run (FastFive.check .five) 4036 4 = true := by decide +kernel
private theorem five4040 : run (FastFive.check .five) 4040 4 = true := by decide +kernel
private theorem five4044 : run (FastFive.check .five) 4044 4 = true := by decide +kernel
private theorem five4048 : run (FastFive.check .five) 4048 4 = true := by decide +kernel
private theorem five4052 : run (FastFive.check .five) 4052 4 = true := by decide +kernel
private theorem five4056 : run (FastFive.check .five) 4056 4 = true := by decide +kernel
private theorem five4060 : run (FastFive.check .five) 4060 4 = true := by decide +kernel
private theorem five4064 : run (FastFive.check .five) 4064 4 = true := by decide +kernel
private theorem five4068 : run (FastFive.check .five) 4068 4 = true := by decide +kernel
private theorem five4072 : run (FastFive.check .five) 4072 4 = true := by decide +kernel
private theorem five4076 : run (FastFive.check .five) 4076 4 = true := by decide +kernel
private theorem five4080 : run (FastFive.check .five) 4080 4 = true := by decide +kernel
private theorem five4084 : run (FastFive.check .five) 4084 4 = true := by decide +kernel
private theorem five4088 : run (FastFive.check .five) 4088 4 = true := by decide +kernel
private theorem five4092 : run (FastFive.check .five) 4092 4 = true := by decide +kernel
private theorem five4096 : run (FastFive.check .five) 4096 4 = true := by decide +kernel
private theorem five4100 : run (FastFive.check .five) 4100 4 = true := by decide +kernel
private theorem five4104 : run (FastFive.check .five) 4104 4 = true := by decide +kernel
private theorem five4108 : run (FastFive.check .five) 4108 4 = true := by decide +kernel
private theorem five4112 : run (FastFive.check .five) 4112 4 = true := by decide +kernel
private theorem five4116 : run (FastFive.check .five) 4116 4 = true := by decide +kernel
private theorem five4120 : run (FastFive.check .five) 4120 4 = true := by decide +kernel
private theorem five4124 : run (FastFive.check .five) 4124 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 4032 4128 := by
  intro i lo hi
  rw [← FastFive.check_eq]
  exact ((join (join (join (join (sound five4032) (join (sound five4036) (sound five4040))) (join (sound five4044) (join (sound five4048) (sound five4052)))) (join (join (sound five4056) (join (sound five4060) (sound five4064))) (join (sound five4068) (join (sound five4072) (sound five4076))))) (join (join (join (sound five4080) (join (sound five4084) (sound five4088))) (join (sound five4092) (join (sound five4096) (sound five4100)))) (join (join (sound five4104) (join (sound five4108) (sound five4112))) (join (sound five4116) (join (sound five4120) (sound five4124)))))) : Span (FastFive.check .five) 4032 4128) i lo hi
end TuranK4Minus.ShapeChecks7.B42
