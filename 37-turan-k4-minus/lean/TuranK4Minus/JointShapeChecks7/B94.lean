import TuranK4Minus.JointEval
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.JointShapeChecks7.B94
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five12032 : run (JointEval.check .five) 12032 4 = true := by decide +kernel
private theorem five12036 : run (JointEval.check .five) 12036 4 = true := by decide +kernel
private theorem five12040 : run (JointEval.check .five) 12040 4 = true := by decide +kernel
private theorem five12044 : run (JointEval.check .five) 12044 4 = true := by decide +kernel
private theorem five12048 : run (JointEval.check .five) 12048 4 = true := by decide +kernel
private theorem five12052 : run (JointEval.check .five) 12052 4 = true := by decide +kernel
private theorem five12056 : run (JointEval.check .five) 12056 4 = true := by decide +kernel
private theorem five12060 : run (JointEval.check .five) 12060 4 = true := by decide +kernel
private theorem five12064 : run (JointEval.check .five) 12064 4 = true := by decide +kernel
private theorem five12068 : run (JointEval.check .five) 12068 4 = true := by decide +kernel
private theorem five12072 : run (JointEval.check .five) 12072 4 = true := by decide +kernel
private theorem five12076 : run (JointEval.check .five) 12076 4 = true := by decide +kernel
private theorem five12080 : run (JointEval.check .five) 12080 4 = true := by decide +kernel
private theorem five12084 : run (JointEval.check .five) 12084 4 = true := by decide +kernel
private theorem five12088 : run (JointEval.check .five) 12088 4 = true := by decide +kernel
private theorem five12092 : run (JointEval.check .five) 12092 4 = true := by decide +kernel
private theorem five12096 : run (JointEval.check .five) 12096 4 = true := by decide +kernel
private theorem five12100 : run (JointEval.check .five) 12100 4 = true := by decide +kernel
private theorem five12104 : run (JointEval.check .five) 12104 4 = true := by decide +kernel
private theorem five12108 : run (JointEval.check .five) 12108 4 = true := by decide +kernel
private theorem five12112 : run (JointEval.check .five) 12112 4 = true := by decide +kernel
private theorem five12116 : run (JointEval.check .five) 12116 4 = true := by decide +kernel
private theorem five12120 : run (JointEval.check .five) 12120 4 = true := by decide +kernel
private theorem five12124 : run (JointEval.check .five) 12124 4 = true := by decide +kernel
private theorem five12128 : run (JointEval.check .five) 12128 4 = true := by decide +kernel
private theorem five12132 : run (JointEval.check .five) 12132 4 = true := by decide +kernel
private theorem five12136 : run (JointEval.check .five) 12136 4 = true := by decide +kernel
private theorem five12140 : run (JointEval.check .five) 12140 4 = true := by decide +kernel
private theorem five12144 : run (JointEval.check .five) 12144 4 = true := by decide +kernel
private theorem five12148 : run (JointEval.check .five) 12148 4 = true := by decide +kernel
private theorem five12152 : run (JointEval.check .five) 12152 4 = true := by decide +kernel
private theorem five12156 : run (JointEval.check .five) 12156 4 = true := by decide +kernel
theorem five : Span (JointEval.check .five) 12032 12160 := (join (join (join (join (join (sound five12032) (sound five12036)) (join (sound five12040) (sound five12044))) (join (join (sound five12048) (sound five12052)) (join (sound five12056) (sound five12060)))) (join (join (join (sound five12064) (sound five12068)) (join (sound five12072) (sound five12076))) (join (join (sound five12080) (sound five12084)) (join (sound five12088) (sound five12092))))) (join (join (join (join (sound five12096) (sound five12100)) (join (sound five12104) (sound five12108))) (join (join (sound five12112) (sound five12116)) (join (sound five12120) (sound five12124)))) (join (join (join (sound five12128) (sound five12132)) (join (sound five12136) (sound five12140))) (join (join (sound five12144) (sound five12148)) (join (sound five12152) (sound five12156))))))
end TuranK4Minus.JointShapeChecks7.B94
