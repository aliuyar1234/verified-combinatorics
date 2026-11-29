import TuranK4Minus.JointEval
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.JointShapeChecks7.B86
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five11008 : run (JointEval.check .five) 11008 4 = true := by decide +kernel
private theorem five11012 : run (JointEval.check .five) 11012 4 = true := by decide +kernel
private theorem five11016 : run (JointEval.check .five) 11016 4 = true := by decide +kernel
private theorem five11020 : run (JointEval.check .five) 11020 4 = true := by decide +kernel
private theorem five11024 : run (JointEval.check .five) 11024 4 = true := by decide +kernel
private theorem five11028 : run (JointEval.check .five) 11028 4 = true := by decide +kernel
private theorem five11032 : run (JointEval.check .five) 11032 4 = true := by decide +kernel
private theorem five11036 : run (JointEval.check .five) 11036 4 = true := by decide +kernel
private theorem five11040 : run (JointEval.check .five) 11040 4 = true := by decide +kernel
private theorem five11044 : run (JointEval.check .five) 11044 4 = true := by decide +kernel
private theorem five11048 : run (JointEval.check .five) 11048 4 = true := by decide +kernel
private theorem five11052 : run (JointEval.check .five) 11052 4 = true := by decide +kernel
private theorem five11056 : run (JointEval.check .five) 11056 4 = true := by decide +kernel
private theorem five11060 : run (JointEval.check .five) 11060 4 = true := by decide +kernel
private theorem five11064 : run (JointEval.check .five) 11064 4 = true := by decide +kernel
private theorem five11068 : run (JointEval.check .five) 11068 4 = true := by decide +kernel
private theorem five11072 : run (JointEval.check .five) 11072 4 = true := by decide +kernel
private theorem five11076 : run (JointEval.check .five) 11076 4 = true := by decide +kernel
private theorem five11080 : run (JointEval.check .five) 11080 4 = true := by decide +kernel
private theorem five11084 : run (JointEval.check .five) 11084 4 = true := by decide +kernel
private theorem five11088 : run (JointEval.check .five) 11088 4 = true := by decide +kernel
private theorem five11092 : run (JointEval.check .five) 11092 4 = true := by decide +kernel
private theorem five11096 : run (JointEval.check .five) 11096 4 = true := by decide +kernel
private theorem five11100 : run (JointEval.check .five) 11100 4 = true := by decide +kernel
private theorem five11104 : run (JointEval.check .five) 11104 4 = true := by decide +kernel
private theorem five11108 : run (JointEval.check .five) 11108 4 = true := by decide +kernel
private theorem five11112 : run (JointEval.check .five) 11112 4 = true := by decide +kernel
private theorem five11116 : run (JointEval.check .five) 11116 4 = true := by decide +kernel
private theorem five11120 : run (JointEval.check .five) 11120 4 = true := by decide +kernel
private theorem five11124 : run (JointEval.check .five) 11124 4 = true := by decide +kernel
private theorem five11128 : run (JointEval.check .five) 11128 4 = true := by decide +kernel
private theorem five11132 : run (JointEval.check .five) 11132 4 = true := by decide +kernel
theorem five : Span (JointEval.check .five) 11008 11136 := (join (join (join (join (join (sound five11008) (sound five11012)) (join (sound five11016) (sound five11020))) (join (join (sound five11024) (sound five11028)) (join (sound five11032) (sound five11036)))) (join (join (join (sound five11040) (sound five11044)) (join (sound five11048) (sound five11052))) (join (join (sound five11056) (sound five11060)) (join (sound five11064) (sound five11068))))) (join (join (join (join (sound five11072) (sound five11076)) (join (sound five11080) (sound five11084))) (join (join (sound five11088) (sound five11092)) (join (sound five11096) (sound five11100)))) (join (join (join (sound five11104) (sound five11108)) (join (sound five11112) (sound five11116))) (join (join (sound five11120) (sound five11124)) (join (sound five11128) (sound five11132))))))
end TuranK4Minus.JointShapeChecks7.B86
