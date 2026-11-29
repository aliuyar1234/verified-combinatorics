import TuranK4Minus.JointEval
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.JointShapeChecks7.B31
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five3968 : run (JointEval.check .five) 3968 4 = true := by decide +kernel
private theorem five3972 : run (JointEval.check .five) 3972 4 = true := by decide +kernel
private theorem five3976 : run (JointEval.check .five) 3976 4 = true := by decide +kernel
private theorem five3980 : run (JointEval.check .five) 3980 4 = true := by decide +kernel
private theorem five3984 : run (JointEval.check .five) 3984 4 = true := by decide +kernel
private theorem five3988 : run (JointEval.check .five) 3988 4 = true := by decide +kernel
private theorem five3992 : run (JointEval.check .five) 3992 4 = true := by decide +kernel
private theorem five3996 : run (JointEval.check .five) 3996 4 = true := by decide +kernel
private theorem five4000 : run (JointEval.check .five) 4000 4 = true := by decide +kernel
private theorem five4004 : run (JointEval.check .five) 4004 4 = true := by decide +kernel
private theorem five4008 : run (JointEval.check .five) 4008 4 = true := by decide +kernel
private theorem five4012 : run (JointEval.check .five) 4012 4 = true := by decide +kernel
private theorem five4016 : run (JointEval.check .five) 4016 4 = true := by decide +kernel
private theorem five4020 : run (JointEval.check .five) 4020 4 = true := by decide +kernel
private theorem five4024 : run (JointEval.check .five) 4024 4 = true := by decide +kernel
private theorem five4028 : run (JointEval.check .five) 4028 4 = true := by decide +kernel
private theorem five4032 : run (JointEval.check .five) 4032 4 = true := by decide +kernel
private theorem five4036 : run (JointEval.check .five) 4036 4 = true := by decide +kernel
private theorem five4040 : run (JointEval.check .five) 4040 4 = true := by decide +kernel
private theorem five4044 : run (JointEval.check .five) 4044 4 = true := by decide +kernel
private theorem five4048 : run (JointEval.check .five) 4048 4 = true := by decide +kernel
private theorem five4052 : run (JointEval.check .five) 4052 4 = true := by decide +kernel
private theorem five4056 : run (JointEval.check .five) 4056 4 = true := by decide +kernel
private theorem five4060 : run (JointEval.check .five) 4060 4 = true := by decide +kernel
private theorem five4064 : run (JointEval.check .five) 4064 4 = true := by decide +kernel
private theorem five4068 : run (JointEval.check .five) 4068 4 = true := by decide +kernel
private theorem five4072 : run (JointEval.check .five) 4072 4 = true := by decide +kernel
private theorem five4076 : run (JointEval.check .five) 4076 4 = true := by decide +kernel
private theorem five4080 : run (JointEval.check .five) 4080 4 = true := by decide +kernel
private theorem five4084 : run (JointEval.check .five) 4084 4 = true := by decide +kernel
private theorem five4088 : run (JointEval.check .five) 4088 4 = true := by decide +kernel
private theorem five4092 : run (JointEval.check .five) 4092 4 = true := by decide +kernel
theorem five : Span (JointEval.check .five) 3968 4096 := (join (join (join (join (join (sound five3968) (sound five3972)) (join (sound five3976) (sound five3980))) (join (join (sound five3984) (sound five3988)) (join (sound five3992) (sound five3996)))) (join (join (join (sound five4000) (sound five4004)) (join (sound five4008) (sound five4012))) (join (join (sound five4016) (sound five4020)) (join (sound five4024) (sound five4028))))) (join (join (join (join (sound five4032) (sound five4036)) (join (sound five4040) (sound five4044))) (join (join (sound five4048) (sound five4052)) (join (sound five4056) (sound five4060)))) (join (join (join (sound five4064) (sound five4068)) (join (sound five4072) (sound five4076))) (join (join (sound five4080) (sound five4084)) (join (sound five4088) (sound five4092))))))
end TuranK4Minus.JointShapeChecks7.B31
