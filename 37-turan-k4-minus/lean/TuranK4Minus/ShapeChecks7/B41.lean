import TuranK4Minus.FastFive
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B41
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five3936 : run (FastFive.check .five) 3936 4 = true := by decide +kernel
private theorem five3940 : run (FastFive.check .five) 3940 4 = true := by decide +kernel
private theorem five3944 : run (FastFive.check .five) 3944 4 = true := by decide +kernel
private theorem five3948 : run (FastFive.check .five) 3948 4 = true := by decide +kernel
private theorem five3952 : run (FastFive.check .five) 3952 4 = true := by decide +kernel
private theorem five3956 : run (FastFive.check .five) 3956 4 = true := by decide +kernel
private theorem five3960 : run (FastFive.check .five) 3960 4 = true := by decide +kernel
private theorem five3964 : run (FastFive.check .five) 3964 4 = true := by decide +kernel
private theorem five3968 : run (FastFive.check .five) 3968 4 = true := by decide +kernel
private theorem five3972 : run (FastFive.check .five) 3972 4 = true := by decide +kernel
private theorem five3976 : run (FastFive.check .five) 3976 4 = true := by decide +kernel
private theorem five3980 : run (FastFive.check .five) 3980 4 = true := by decide +kernel
private theorem five3984 : run (FastFive.check .five) 3984 4 = true := by decide +kernel
private theorem five3988 : run (FastFive.check .five) 3988 4 = true := by decide +kernel
private theorem five3992 : run (FastFive.check .five) 3992 4 = true := by decide +kernel
private theorem five3996 : run (FastFive.check .five) 3996 4 = true := by decide +kernel
private theorem five4000 : run (FastFive.check .five) 4000 4 = true := by decide +kernel
private theorem five4004 : run (FastFive.check .five) 4004 4 = true := by decide +kernel
private theorem five4008 : run (FastFive.check .five) 4008 4 = true := by decide +kernel
private theorem five4012 : run (FastFive.check .five) 4012 4 = true := by decide +kernel
private theorem five4016 : run (FastFive.check .five) 4016 4 = true := by decide +kernel
private theorem five4020 : run (FastFive.check .five) 4020 4 = true := by decide +kernel
private theorem five4024 : run (FastFive.check .five) 4024 4 = true := by decide +kernel
private theorem five4028 : run (FastFive.check .five) 4028 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 3936 4032 := by
  intro i lo hi
  rw [← FastFive.check_eq]
  exact ((join (join (join (join (sound five3936) (join (sound five3940) (sound five3944))) (join (sound five3948) (join (sound five3952) (sound five3956)))) (join (join (sound five3960) (join (sound five3964) (sound five3968))) (join (sound five3972) (join (sound five3976) (sound five3980))))) (join (join (join (sound five3984) (join (sound five3988) (sound five3992))) (join (sound five3996) (join (sound five4000) (sound five4004)))) (join (join (sound five4008) (join (sound five4012) (sound five4016))) (join (sound five4020) (join (sound five4024) (sound five4028)))))) : Span (FastFive.check .five) 3936 4032) i lo hi
end TuranK4Minus.ShapeChecks7.B41
