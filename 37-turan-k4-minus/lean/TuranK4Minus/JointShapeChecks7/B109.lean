import TuranK4Minus.JointEval
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.JointShapeChecks7.B109
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five13952 : run (JointEval.check .five) 13952 4 = true := by decide +kernel
private theorem five13956 : run (JointEval.check .five) 13956 4 = true := by decide +kernel
private theorem five13960 : run (JointEval.check .five) 13960 4 = true := by decide +kernel
private theorem five13964 : run (JointEval.check .five) 13964 4 = true := by decide +kernel
private theorem five13968 : run (JointEval.check .five) 13968 4 = true := by decide +kernel
private theorem five13972 : run (JointEval.check .five) 13972 4 = true := by decide +kernel
private theorem five13976 : run (JointEval.check .five) 13976 4 = true := by decide +kernel
private theorem five13980 : run (JointEval.check .five) 13980 4 = true := by decide +kernel
private theorem five13984 : run (JointEval.check .five) 13984 4 = true := by decide +kernel
private theorem five13988 : run (JointEval.check .five) 13988 4 = true := by decide +kernel
private theorem five13992 : run (JointEval.check .five) 13992 4 = true := by decide +kernel
private theorem five13996 : run (JointEval.check .five) 13996 4 = true := by decide +kernel
private theorem five14000 : run (JointEval.check .five) 14000 4 = true := by decide +kernel
private theorem five14004 : run (JointEval.check .five) 14004 4 = true := by decide +kernel
private theorem five14008 : run (JointEval.check .five) 14008 4 = true := by decide +kernel
private theorem five14012 : run (JointEval.check .five) 14012 4 = true := by decide +kernel
private theorem five14016 : run (JointEval.check .five) 14016 4 = true := by decide +kernel
private theorem five14020 : run (JointEval.check .five) 14020 4 = true := by decide +kernel
private theorem five14024 : run (JointEval.check .five) 14024 4 = true := by decide +kernel
private theorem five14028 : run (JointEval.check .five) 14028 4 = true := by decide +kernel
private theorem five14032 : run (JointEval.check .five) 14032 4 = true := by decide +kernel
private theorem five14036 : run (JointEval.check .five) 14036 4 = true := by decide +kernel
private theorem five14040 : run (JointEval.check .five) 14040 4 = true := by decide +kernel
private theorem five14044 : run (JointEval.check .five) 14044 4 = true := by decide +kernel
private theorem five14048 : run (JointEval.check .five) 14048 4 = true := by decide +kernel
private theorem five14052 : run (JointEval.check .five) 14052 4 = true := by decide +kernel
private theorem five14056 : run (JointEval.check .five) 14056 4 = true := by decide +kernel
private theorem five14060 : run (JointEval.check .five) 14060 4 = true := by decide +kernel
private theorem five14064 : run (JointEval.check .five) 14064 4 = true := by decide +kernel
private theorem five14068 : run (JointEval.check .five) 14068 4 = true := by decide +kernel
private theorem five14072 : run (JointEval.check .five) 14072 4 = true := by decide +kernel
private theorem five14076 : run (JointEval.check .five) 14076 4 = true := by decide +kernel
theorem five : Span (JointEval.check .five) 13952 14080 := (join (join (join (join (join (sound five13952) (sound five13956)) (join (sound five13960) (sound five13964))) (join (join (sound five13968) (sound five13972)) (join (sound five13976) (sound five13980)))) (join (join (join (sound five13984) (sound five13988)) (join (sound five13992) (sound five13996))) (join (join (sound five14000) (sound five14004)) (join (sound five14008) (sound five14012))))) (join (join (join (join (sound five14016) (sound five14020)) (join (sound five14024) (sound five14028))) (join (join (sound five14032) (sound five14036)) (join (sound five14040) (sound five14044)))) (join (join (join (sound five14048) (sound five14052)) (join (sound five14056) (sound five14060))) (join (join (sound five14064) (sound five14068)) (join (sound five14072) (sound five14076))))))
end TuranK4Minus.JointShapeChecks7.B109
