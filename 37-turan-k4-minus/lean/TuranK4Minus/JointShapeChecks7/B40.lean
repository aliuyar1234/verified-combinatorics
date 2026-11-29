import TuranK4Minus.JointEval
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.JointShapeChecks7.B40
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five5120 : run (JointEval.check .five) 5120 4 = true := by decide +kernel
private theorem five5124 : run (JointEval.check .five) 5124 4 = true := by decide +kernel
private theorem five5128 : run (JointEval.check .five) 5128 4 = true := by decide +kernel
private theorem five5132 : run (JointEval.check .five) 5132 4 = true := by decide +kernel
private theorem five5136 : run (JointEval.check .five) 5136 4 = true := by decide +kernel
private theorem five5140 : run (JointEval.check .five) 5140 4 = true := by decide +kernel
private theorem five5144 : run (JointEval.check .five) 5144 4 = true := by decide +kernel
private theorem five5148 : run (JointEval.check .five) 5148 4 = true := by decide +kernel
private theorem five5152 : run (JointEval.check .five) 5152 4 = true := by decide +kernel
private theorem five5156 : run (JointEval.check .five) 5156 4 = true := by decide +kernel
private theorem five5160 : run (JointEval.check .five) 5160 4 = true := by decide +kernel
private theorem five5164 : run (JointEval.check .five) 5164 4 = true := by decide +kernel
private theorem five5168 : run (JointEval.check .five) 5168 4 = true := by decide +kernel
private theorem five5172 : run (JointEval.check .five) 5172 4 = true := by decide +kernel
private theorem five5176 : run (JointEval.check .five) 5176 4 = true := by decide +kernel
private theorem five5180 : run (JointEval.check .five) 5180 4 = true := by decide +kernel
private theorem five5184 : run (JointEval.check .five) 5184 4 = true := by decide +kernel
private theorem five5188 : run (JointEval.check .five) 5188 4 = true := by decide +kernel
private theorem five5192 : run (JointEval.check .five) 5192 4 = true := by decide +kernel
private theorem five5196 : run (JointEval.check .five) 5196 4 = true := by decide +kernel
private theorem five5200 : run (JointEval.check .five) 5200 4 = true := by decide +kernel
private theorem five5204 : run (JointEval.check .five) 5204 4 = true := by decide +kernel
private theorem five5208 : run (JointEval.check .five) 5208 4 = true := by decide +kernel
private theorem five5212 : run (JointEval.check .five) 5212 4 = true := by decide +kernel
private theorem five5216 : run (JointEval.check .five) 5216 4 = true := by decide +kernel
private theorem five5220 : run (JointEval.check .five) 5220 4 = true := by decide +kernel
private theorem five5224 : run (JointEval.check .five) 5224 4 = true := by decide +kernel
private theorem five5228 : run (JointEval.check .five) 5228 4 = true := by decide +kernel
private theorem five5232 : run (JointEval.check .five) 5232 4 = true := by decide +kernel
private theorem five5236 : run (JointEval.check .five) 5236 4 = true := by decide +kernel
private theorem five5240 : run (JointEval.check .five) 5240 4 = true := by decide +kernel
private theorem five5244 : run (JointEval.check .five) 5244 4 = true := by decide +kernel
theorem five : Span (JointEval.check .five) 5120 5248 := (join (join (join (join (join (sound five5120) (sound five5124)) (join (sound five5128) (sound five5132))) (join (join (sound five5136) (sound five5140)) (join (sound five5144) (sound five5148)))) (join (join (join (sound five5152) (sound five5156)) (join (sound five5160) (sound five5164))) (join (join (sound five5168) (sound five5172)) (join (sound five5176) (sound five5180))))) (join (join (join (join (sound five5184) (sound five5188)) (join (sound five5192) (sound five5196))) (join (join (sound five5200) (sound five5204)) (join (sound five5208) (sound five5212)))) (join (join (join (sound five5216) (sound five5220)) (join (sound five5224) (sound five5228))) (join (join (sound five5232) (sound five5236)) (join (sound five5240) (sound five5244))))))
end TuranK4Minus.JointShapeChecks7.B40
