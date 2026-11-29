import TuranK4Minus.JointEval
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.JointShapeChecks7.B102
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five13056 : run (JointEval.check .five) 13056 4 = true := by decide +kernel
private theorem five13060 : run (JointEval.check .five) 13060 4 = true := by decide +kernel
private theorem five13064 : run (JointEval.check .five) 13064 4 = true := by decide +kernel
private theorem five13068 : run (JointEval.check .five) 13068 4 = true := by decide +kernel
private theorem five13072 : run (JointEval.check .five) 13072 4 = true := by decide +kernel
private theorem five13076 : run (JointEval.check .five) 13076 4 = true := by decide +kernel
private theorem five13080 : run (JointEval.check .five) 13080 4 = true := by decide +kernel
private theorem five13084 : run (JointEval.check .five) 13084 4 = true := by decide +kernel
private theorem five13088 : run (JointEval.check .five) 13088 4 = true := by decide +kernel
private theorem five13092 : run (JointEval.check .five) 13092 4 = true := by decide +kernel
private theorem five13096 : run (JointEval.check .five) 13096 4 = true := by decide +kernel
private theorem five13100 : run (JointEval.check .five) 13100 4 = true := by decide +kernel
private theorem five13104 : run (JointEval.check .five) 13104 4 = true := by decide +kernel
private theorem five13108 : run (JointEval.check .five) 13108 4 = true := by decide +kernel
private theorem five13112 : run (JointEval.check .five) 13112 4 = true := by decide +kernel
private theorem five13116 : run (JointEval.check .five) 13116 4 = true := by decide +kernel
private theorem five13120 : run (JointEval.check .five) 13120 4 = true := by decide +kernel
private theorem five13124 : run (JointEval.check .five) 13124 4 = true := by decide +kernel
private theorem five13128 : run (JointEval.check .five) 13128 4 = true := by decide +kernel
private theorem five13132 : run (JointEval.check .five) 13132 4 = true := by decide +kernel
private theorem five13136 : run (JointEval.check .five) 13136 4 = true := by decide +kernel
private theorem five13140 : run (JointEval.check .five) 13140 4 = true := by decide +kernel
private theorem five13144 : run (JointEval.check .five) 13144 4 = true := by decide +kernel
private theorem five13148 : run (JointEval.check .five) 13148 4 = true := by decide +kernel
private theorem five13152 : run (JointEval.check .five) 13152 4 = true := by decide +kernel
private theorem five13156 : run (JointEval.check .five) 13156 4 = true := by decide +kernel
private theorem five13160 : run (JointEval.check .five) 13160 4 = true := by decide +kernel
private theorem five13164 : run (JointEval.check .five) 13164 4 = true := by decide +kernel
private theorem five13168 : run (JointEval.check .five) 13168 4 = true := by decide +kernel
private theorem five13172 : run (JointEval.check .five) 13172 4 = true := by decide +kernel
private theorem five13176 : run (JointEval.check .five) 13176 4 = true := by decide +kernel
private theorem five13180 : run (JointEval.check .five) 13180 4 = true := by decide +kernel
theorem five : Span (JointEval.check .five) 13056 13184 := (join (join (join (join (join (sound five13056) (sound five13060)) (join (sound five13064) (sound five13068))) (join (join (sound five13072) (sound five13076)) (join (sound five13080) (sound five13084)))) (join (join (join (sound five13088) (sound five13092)) (join (sound five13096) (sound five13100))) (join (join (sound five13104) (sound five13108)) (join (sound five13112) (sound five13116))))) (join (join (join (join (sound five13120) (sound five13124)) (join (sound five13128) (sound five13132))) (join (join (sound five13136) (sound five13140)) (join (sound five13144) (sound five13148)))) (join (join (join (sound five13152) (sound five13156)) (join (sound five13160) (sound five13164))) (join (join (sound five13168) (sound five13172)) (join (sound five13176) (sound five13180))))))
end TuranK4Minus.JointShapeChecks7.B102
