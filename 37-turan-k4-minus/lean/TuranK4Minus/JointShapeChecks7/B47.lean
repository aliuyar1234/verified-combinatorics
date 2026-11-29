import TuranK4Minus.JointEval
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.JointShapeChecks7.B47
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five6016 : run (JointEval.check .five) 6016 4 = true := by decide +kernel
private theorem five6020 : run (JointEval.check .five) 6020 4 = true := by decide +kernel
private theorem five6024 : run (JointEval.check .five) 6024 4 = true := by decide +kernel
private theorem five6028 : run (JointEval.check .five) 6028 4 = true := by decide +kernel
private theorem five6032 : run (JointEval.check .five) 6032 4 = true := by decide +kernel
private theorem five6036 : run (JointEval.check .five) 6036 4 = true := by decide +kernel
private theorem five6040 : run (JointEval.check .five) 6040 4 = true := by decide +kernel
private theorem five6044 : run (JointEval.check .five) 6044 4 = true := by decide +kernel
private theorem five6048 : run (JointEval.check .five) 6048 4 = true := by decide +kernel
private theorem five6052 : run (JointEval.check .five) 6052 4 = true := by decide +kernel
private theorem five6056 : run (JointEval.check .five) 6056 4 = true := by decide +kernel
private theorem five6060 : run (JointEval.check .five) 6060 4 = true := by decide +kernel
private theorem five6064 : run (JointEval.check .five) 6064 4 = true := by decide +kernel
private theorem five6068 : run (JointEval.check .five) 6068 4 = true := by decide +kernel
private theorem five6072 : run (JointEval.check .five) 6072 4 = true := by decide +kernel
private theorem five6076 : run (JointEval.check .five) 6076 4 = true := by decide +kernel
private theorem five6080 : run (JointEval.check .five) 6080 4 = true := by decide +kernel
private theorem five6084 : run (JointEval.check .five) 6084 4 = true := by decide +kernel
private theorem five6088 : run (JointEval.check .five) 6088 4 = true := by decide +kernel
private theorem five6092 : run (JointEval.check .five) 6092 4 = true := by decide +kernel
private theorem five6096 : run (JointEval.check .five) 6096 4 = true := by decide +kernel
private theorem five6100 : run (JointEval.check .five) 6100 4 = true := by decide +kernel
private theorem five6104 : run (JointEval.check .five) 6104 4 = true := by decide +kernel
private theorem five6108 : run (JointEval.check .five) 6108 4 = true := by decide +kernel
private theorem five6112 : run (JointEval.check .five) 6112 4 = true := by decide +kernel
private theorem five6116 : run (JointEval.check .five) 6116 4 = true := by decide +kernel
private theorem five6120 : run (JointEval.check .five) 6120 4 = true := by decide +kernel
private theorem five6124 : run (JointEval.check .five) 6124 4 = true := by decide +kernel
private theorem five6128 : run (JointEval.check .five) 6128 4 = true := by decide +kernel
private theorem five6132 : run (JointEval.check .five) 6132 4 = true := by decide +kernel
private theorem five6136 : run (JointEval.check .five) 6136 4 = true := by decide +kernel
private theorem five6140 : run (JointEval.check .five) 6140 4 = true := by decide +kernel
theorem five : Span (JointEval.check .five) 6016 6144 := (join (join (join (join (join (sound five6016) (sound five6020)) (join (sound five6024) (sound five6028))) (join (join (sound five6032) (sound five6036)) (join (sound five6040) (sound five6044)))) (join (join (join (sound five6048) (sound five6052)) (join (sound five6056) (sound five6060))) (join (join (sound five6064) (sound five6068)) (join (sound five6072) (sound five6076))))) (join (join (join (join (sound five6080) (sound five6084)) (join (sound five6088) (sound five6092))) (join (join (sound five6096) (sound five6100)) (join (sound five6104) (sound five6108)))) (join (join (join (sound five6112) (sound five6116)) (join (sound five6120) (sound five6124))) (join (join (sound five6128) (sound five6132)) (join (sound five6136) (sound five6140))))))
end TuranK4Minus.JointShapeChecks7.B47
