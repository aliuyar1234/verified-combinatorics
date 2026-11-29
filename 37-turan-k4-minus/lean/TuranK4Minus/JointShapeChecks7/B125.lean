import TuranK4Minus.JointEval
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.JointShapeChecks7.B125
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five16000 : run (JointEval.check .five) 16000 4 = true := by decide +kernel
private theorem five16004 : run (JointEval.check .five) 16004 4 = true := by decide +kernel
private theorem five16008 : run (JointEval.check .five) 16008 4 = true := by decide +kernel
private theorem five16012 : run (JointEval.check .five) 16012 4 = true := by decide +kernel
private theorem five16016 : run (JointEval.check .five) 16016 4 = true := by decide +kernel
private theorem five16020 : run (JointEval.check .five) 16020 4 = true := by decide +kernel
private theorem five16024 : run (JointEval.check .five) 16024 4 = true := by decide +kernel
private theorem five16028 : run (JointEval.check .five) 16028 4 = true := by decide +kernel
private theorem five16032 : run (JointEval.check .five) 16032 4 = true := by decide +kernel
private theorem five16036 : run (JointEval.check .five) 16036 4 = true := by decide +kernel
private theorem five16040 : run (JointEval.check .five) 16040 4 = true := by decide +kernel
private theorem five16044 : run (JointEval.check .five) 16044 4 = true := by decide +kernel
private theorem five16048 : run (JointEval.check .five) 16048 4 = true := by decide +kernel
private theorem five16052 : run (JointEval.check .five) 16052 4 = true := by decide +kernel
private theorem five16056 : run (JointEval.check .five) 16056 4 = true := by decide +kernel
private theorem five16060 : run (JointEval.check .five) 16060 4 = true := by decide +kernel
private theorem five16064 : run (JointEval.check .five) 16064 4 = true := by decide +kernel
private theorem five16068 : run (JointEval.check .five) 16068 4 = true := by decide +kernel
private theorem five16072 : run (JointEval.check .five) 16072 4 = true := by decide +kernel
private theorem five16076 : run (JointEval.check .five) 16076 4 = true := by decide +kernel
private theorem five16080 : run (JointEval.check .five) 16080 4 = true := by decide +kernel
private theorem five16084 : run (JointEval.check .five) 16084 4 = true := by decide +kernel
private theorem five16088 : run (JointEval.check .five) 16088 4 = true := by decide +kernel
private theorem five16092 : run (JointEval.check .five) 16092 4 = true := by decide +kernel
private theorem five16096 : run (JointEval.check .five) 16096 4 = true := by decide +kernel
private theorem five16100 : run (JointEval.check .five) 16100 4 = true := by decide +kernel
private theorem five16104 : run (JointEval.check .five) 16104 4 = true := by decide +kernel
private theorem five16108 : run (JointEval.check .five) 16108 4 = true := by decide +kernel
private theorem five16112 : run (JointEval.check .five) 16112 4 = true := by decide +kernel
private theorem five16116 : run (JointEval.check .five) 16116 4 = true := by decide +kernel
private theorem five16120 : run (JointEval.check .five) 16120 4 = true := by decide +kernel
private theorem five16124 : run (JointEval.check .five) 16124 4 = true := by decide +kernel
theorem five : Span (JointEval.check .five) 16000 16128 := (join (join (join (join (join (sound five16000) (sound five16004)) (join (sound five16008) (sound five16012))) (join (join (sound five16016) (sound five16020)) (join (sound five16024) (sound five16028)))) (join (join (join (sound five16032) (sound five16036)) (join (sound five16040) (sound five16044))) (join (join (sound five16048) (sound five16052)) (join (sound five16056) (sound five16060))))) (join (join (join (join (sound five16064) (sound five16068)) (join (sound five16072) (sound five16076))) (join (join (sound five16080) (sound five16084)) (join (sound five16088) (sound five16092)))) (join (join (join (sound five16096) (sound five16100)) (join (sound five16104) (sound five16108))) (join (join (sound five16112) (sound five16116)) (join (sound five16120) (sound five16124))))))
end TuranK4Minus.JointShapeChecks7.B125
