import TuranK4Minus.JointEval
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.JointShapeChecks7.B117
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five14976 : run (JointEval.check .five) 14976 4 = true := by decide +kernel
private theorem five14980 : run (JointEval.check .five) 14980 4 = true := by decide +kernel
private theorem five14984 : run (JointEval.check .five) 14984 4 = true := by decide +kernel
private theorem five14988 : run (JointEval.check .five) 14988 4 = true := by decide +kernel
private theorem five14992 : run (JointEval.check .five) 14992 4 = true := by decide +kernel
private theorem five14996 : run (JointEval.check .five) 14996 4 = true := by decide +kernel
private theorem five15000 : run (JointEval.check .five) 15000 4 = true := by decide +kernel
private theorem five15004 : run (JointEval.check .five) 15004 4 = true := by decide +kernel
private theorem five15008 : run (JointEval.check .five) 15008 4 = true := by decide +kernel
private theorem five15012 : run (JointEval.check .five) 15012 4 = true := by decide +kernel
private theorem five15016 : run (JointEval.check .five) 15016 4 = true := by decide +kernel
private theorem five15020 : run (JointEval.check .five) 15020 4 = true := by decide +kernel
private theorem five15024 : run (JointEval.check .five) 15024 4 = true := by decide +kernel
private theorem five15028 : run (JointEval.check .five) 15028 4 = true := by decide +kernel
private theorem five15032 : run (JointEval.check .five) 15032 4 = true := by decide +kernel
private theorem five15036 : run (JointEval.check .five) 15036 4 = true := by decide +kernel
private theorem five15040 : run (JointEval.check .five) 15040 4 = true := by decide +kernel
private theorem five15044 : run (JointEval.check .five) 15044 4 = true := by decide +kernel
private theorem five15048 : run (JointEval.check .five) 15048 4 = true := by decide +kernel
private theorem five15052 : run (JointEval.check .five) 15052 4 = true := by decide +kernel
private theorem five15056 : run (JointEval.check .five) 15056 4 = true := by decide +kernel
private theorem five15060 : run (JointEval.check .five) 15060 4 = true := by decide +kernel
private theorem five15064 : run (JointEval.check .five) 15064 4 = true := by decide +kernel
private theorem five15068 : run (JointEval.check .five) 15068 4 = true := by decide +kernel
private theorem five15072 : run (JointEval.check .five) 15072 4 = true := by decide +kernel
private theorem five15076 : run (JointEval.check .five) 15076 4 = true := by decide +kernel
private theorem five15080 : run (JointEval.check .five) 15080 4 = true := by decide +kernel
private theorem five15084 : run (JointEval.check .five) 15084 4 = true := by decide +kernel
private theorem five15088 : run (JointEval.check .five) 15088 4 = true := by decide +kernel
private theorem five15092 : run (JointEval.check .five) 15092 4 = true := by decide +kernel
private theorem five15096 : run (JointEval.check .five) 15096 4 = true := by decide +kernel
private theorem five15100 : run (JointEval.check .five) 15100 4 = true := by decide +kernel
theorem five : Span (JointEval.check .five) 14976 15104 := (join (join (join (join (join (sound five14976) (sound five14980)) (join (sound five14984) (sound five14988))) (join (join (sound five14992) (sound five14996)) (join (sound five15000) (sound five15004)))) (join (join (join (sound five15008) (sound five15012)) (join (sound five15016) (sound five15020))) (join (join (sound five15024) (sound five15028)) (join (sound five15032) (sound five15036))))) (join (join (join (join (sound five15040) (sound five15044)) (join (sound five15048) (sound five15052))) (join (join (sound five15056) (sound five15060)) (join (sound five15064) (sound five15068)))) (join (join (join (sound five15072) (sound five15076)) (join (sound five15080) (sound five15084))) (join (join (sound five15088) (sound five15092)) (join (sound five15096) (sound five15100))))))
end TuranK4Minus.JointShapeChecks7.B117
