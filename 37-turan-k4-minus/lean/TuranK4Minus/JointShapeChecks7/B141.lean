import TuranK4Minus.JointEval
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.JointShapeChecks7.B141
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five18048 : run (JointEval.check .five) 18048 4 = true := by decide +kernel
private theorem five18052 : run (JointEval.check .five) 18052 4 = true := by decide +kernel
private theorem five18056 : run (JointEval.check .five) 18056 4 = true := by decide +kernel
private theorem five18060 : run (JointEval.check .five) 18060 4 = true := by decide +kernel
private theorem five18064 : run (JointEval.check .five) 18064 4 = true := by decide +kernel
private theorem five18068 : run (JointEval.check .five) 18068 4 = true := by decide +kernel
private theorem five18072 : run (JointEval.check .five) 18072 4 = true := by decide +kernel
private theorem five18076 : run (JointEval.check .five) 18076 4 = true := by decide +kernel
private theorem five18080 : run (JointEval.check .five) 18080 4 = true := by decide +kernel
private theorem five18084 : run (JointEval.check .five) 18084 4 = true := by decide +kernel
private theorem five18088 : run (JointEval.check .five) 18088 4 = true := by decide +kernel
private theorem five18092 : run (JointEval.check .five) 18092 4 = true := by decide +kernel
private theorem five18096 : run (JointEval.check .five) 18096 4 = true := by decide +kernel
private theorem five18100 : run (JointEval.check .five) 18100 4 = true := by decide +kernel
private theorem five18104 : run (JointEval.check .five) 18104 4 = true := by decide +kernel
private theorem five18108 : run (JointEval.check .five) 18108 4 = true := by decide +kernel
private theorem five18112 : run (JointEval.check .five) 18112 4 = true := by decide +kernel
private theorem five18116 : run (JointEval.check .five) 18116 4 = true := by decide +kernel
private theorem five18120 : run (JointEval.check .five) 18120 4 = true := by decide +kernel
private theorem five18124 : run (JointEval.check .five) 18124 4 = true := by decide +kernel
private theorem five18128 : run (JointEval.check .five) 18128 4 = true := by decide +kernel
private theorem five18132 : run (JointEval.check .five) 18132 4 = true := by decide +kernel
private theorem five18136 : run (JointEval.check .five) 18136 4 = true := by decide +kernel
private theorem five18140 : run (JointEval.check .five) 18140 4 = true := by decide +kernel
private theorem five18144 : run (JointEval.check .five) 18144 4 = true := by decide +kernel
private theorem five18148 : run (JointEval.check .five) 18148 4 = true := by decide +kernel
private theorem five18152 : run (JointEval.check .five) 18152 4 = true := by decide +kernel
private theorem five18156 : run (JointEval.check .five) 18156 4 = true := by decide +kernel
private theorem five18160 : run (JointEval.check .five) 18160 4 = true := by decide +kernel
private theorem five18164 : run (JointEval.check .five) 18164 4 = true := by decide +kernel
private theorem five18168 : run (JointEval.check .five) 18168 4 = true := by decide +kernel
private theorem five18172 : run (JointEval.check .five) 18172 4 = true := by decide +kernel
theorem five : Span (JointEval.check .five) 18048 18176 := (join (join (join (join (join (sound five18048) (sound five18052)) (join (sound five18056) (sound five18060))) (join (join (sound five18064) (sound five18068)) (join (sound five18072) (sound five18076)))) (join (join (join (sound five18080) (sound five18084)) (join (sound five18088) (sound five18092))) (join (join (sound five18096) (sound five18100)) (join (sound five18104) (sound five18108))))) (join (join (join (join (sound five18112) (sound five18116)) (join (sound five18120) (sound five18124))) (join (join (sound five18128) (sound five18132)) (join (sound five18136) (sound five18140)))) (join (join (join (sound five18144) (sound five18148)) (join (sound five18152) (sound five18156))) (join (join (sound five18160) (sound five18164)) (join (sound five18168) (sound five18172))))))
end TuranK4Minus.JointShapeChecks7.B141
