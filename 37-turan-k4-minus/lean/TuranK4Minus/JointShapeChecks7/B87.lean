import TuranK4Minus.JointEval
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.JointShapeChecks7.B87
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five11136 : run (JointEval.check .five) 11136 4 = true := by decide +kernel
private theorem five11140 : run (JointEval.check .five) 11140 4 = true := by decide +kernel
private theorem five11144 : run (JointEval.check .five) 11144 4 = true := by decide +kernel
private theorem five11148 : run (JointEval.check .five) 11148 4 = true := by decide +kernel
private theorem five11152 : run (JointEval.check .five) 11152 4 = true := by decide +kernel
private theorem five11156 : run (JointEval.check .five) 11156 4 = true := by decide +kernel
private theorem five11160 : run (JointEval.check .five) 11160 4 = true := by decide +kernel
private theorem five11164 : run (JointEval.check .five) 11164 4 = true := by decide +kernel
private theorem five11168 : run (JointEval.check .five) 11168 4 = true := by decide +kernel
private theorem five11172 : run (JointEval.check .five) 11172 4 = true := by decide +kernel
private theorem five11176 : run (JointEval.check .five) 11176 4 = true := by decide +kernel
private theorem five11180 : run (JointEval.check .five) 11180 4 = true := by decide +kernel
private theorem five11184 : run (JointEval.check .five) 11184 4 = true := by decide +kernel
private theorem five11188 : run (JointEval.check .five) 11188 4 = true := by decide +kernel
private theorem five11192 : run (JointEval.check .five) 11192 4 = true := by decide +kernel
private theorem five11196 : run (JointEval.check .five) 11196 4 = true := by decide +kernel
private theorem five11200 : run (JointEval.check .five) 11200 4 = true := by decide +kernel
private theorem five11204 : run (JointEval.check .five) 11204 4 = true := by decide +kernel
private theorem five11208 : run (JointEval.check .five) 11208 4 = true := by decide +kernel
private theorem five11212 : run (JointEval.check .five) 11212 4 = true := by decide +kernel
private theorem five11216 : run (JointEval.check .five) 11216 4 = true := by decide +kernel
private theorem five11220 : run (JointEval.check .five) 11220 4 = true := by decide +kernel
private theorem five11224 : run (JointEval.check .five) 11224 4 = true := by decide +kernel
private theorem five11228 : run (JointEval.check .five) 11228 4 = true := by decide +kernel
private theorem five11232 : run (JointEval.check .five) 11232 4 = true := by decide +kernel
private theorem five11236 : run (JointEval.check .five) 11236 4 = true := by decide +kernel
private theorem five11240 : run (JointEval.check .five) 11240 4 = true := by decide +kernel
private theorem five11244 : run (JointEval.check .five) 11244 4 = true := by decide +kernel
private theorem five11248 : run (JointEval.check .five) 11248 4 = true := by decide +kernel
private theorem five11252 : run (JointEval.check .five) 11252 4 = true := by decide +kernel
private theorem five11256 : run (JointEval.check .five) 11256 4 = true := by decide +kernel
private theorem five11260 : run (JointEval.check .five) 11260 4 = true := by decide +kernel
theorem five : Span (JointEval.check .five) 11136 11264 := (join (join (join (join (join (sound five11136) (sound five11140)) (join (sound five11144) (sound five11148))) (join (join (sound five11152) (sound five11156)) (join (sound five11160) (sound five11164)))) (join (join (join (sound five11168) (sound five11172)) (join (sound five11176) (sound five11180))) (join (join (sound five11184) (sound five11188)) (join (sound five11192) (sound five11196))))) (join (join (join (join (sound five11200) (sound five11204)) (join (sound five11208) (sound five11212))) (join (join (sound five11216) (sound five11220)) (join (sound five11224) (sound five11228)))) (join (join (join (sound five11232) (sound five11236)) (join (sound five11240) (sound five11244))) (join (join (sound five11248) (sound five11252)) (join (sound five11256) (sound five11260))))))
end TuranK4Minus.JointShapeChecks7.B87
