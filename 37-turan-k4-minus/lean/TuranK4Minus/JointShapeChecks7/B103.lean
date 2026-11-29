import TuranK4Minus.JointEval
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.JointShapeChecks7.B103
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five13184 : run (JointEval.check .five) 13184 4 = true := by decide +kernel
private theorem five13188 : run (JointEval.check .five) 13188 4 = true := by decide +kernel
private theorem five13192 : run (JointEval.check .five) 13192 4 = true := by decide +kernel
private theorem five13196 : run (JointEval.check .five) 13196 4 = true := by decide +kernel
private theorem five13200 : run (JointEval.check .five) 13200 4 = true := by decide +kernel
private theorem five13204 : run (JointEval.check .five) 13204 4 = true := by decide +kernel
private theorem five13208 : run (JointEval.check .five) 13208 4 = true := by decide +kernel
private theorem five13212 : run (JointEval.check .five) 13212 4 = true := by decide +kernel
private theorem five13216 : run (JointEval.check .five) 13216 4 = true := by decide +kernel
private theorem five13220 : run (JointEval.check .five) 13220 4 = true := by decide +kernel
private theorem five13224 : run (JointEval.check .five) 13224 4 = true := by decide +kernel
private theorem five13228 : run (JointEval.check .five) 13228 4 = true := by decide +kernel
private theorem five13232 : run (JointEval.check .five) 13232 4 = true := by decide +kernel
private theorem five13236 : run (JointEval.check .five) 13236 4 = true := by decide +kernel
private theorem five13240 : run (JointEval.check .five) 13240 4 = true := by decide +kernel
private theorem five13244 : run (JointEval.check .five) 13244 4 = true := by decide +kernel
private theorem five13248 : run (JointEval.check .five) 13248 4 = true := by decide +kernel
private theorem five13252 : run (JointEval.check .five) 13252 4 = true := by decide +kernel
private theorem five13256 : run (JointEval.check .five) 13256 4 = true := by decide +kernel
private theorem five13260 : run (JointEval.check .five) 13260 4 = true := by decide +kernel
private theorem five13264 : run (JointEval.check .five) 13264 4 = true := by decide +kernel
private theorem five13268 : run (JointEval.check .five) 13268 4 = true := by decide +kernel
private theorem five13272 : run (JointEval.check .five) 13272 4 = true := by decide +kernel
private theorem five13276 : run (JointEval.check .five) 13276 4 = true := by decide +kernel
private theorem five13280 : run (JointEval.check .five) 13280 4 = true := by decide +kernel
private theorem five13284 : run (JointEval.check .five) 13284 4 = true := by decide +kernel
private theorem five13288 : run (JointEval.check .five) 13288 4 = true := by decide +kernel
private theorem five13292 : run (JointEval.check .five) 13292 4 = true := by decide +kernel
private theorem five13296 : run (JointEval.check .five) 13296 4 = true := by decide +kernel
private theorem five13300 : run (JointEval.check .five) 13300 4 = true := by decide +kernel
private theorem five13304 : run (JointEval.check .five) 13304 4 = true := by decide +kernel
private theorem five13308 : run (JointEval.check .five) 13308 4 = true := by decide +kernel
theorem five : Span (JointEval.check .five) 13184 13312 := (join (join (join (join (join (sound five13184) (sound five13188)) (join (sound five13192) (sound five13196))) (join (join (sound five13200) (sound five13204)) (join (sound five13208) (sound five13212)))) (join (join (join (sound five13216) (sound five13220)) (join (sound five13224) (sound five13228))) (join (join (sound five13232) (sound five13236)) (join (sound five13240) (sound five13244))))) (join (join (join (join (sound five13248) (sound five13252)) (join (sound five13256) (sound five13260))) (join (join (sound five13264) (sound five13268)) (join (sound five13272) (sound five13276)))) (join (join (join (sound five13280) (sound five13284)) (join (sound five13288) (sound five13292))) (join (join (sound five13296) (sound five13300)) (join (sound five13304) (sound five13308))))))
end TuranK4Minus.JointShapeChecks7.B103
