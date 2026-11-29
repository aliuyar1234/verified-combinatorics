import TuranK4Minus.JointEval
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.JointShapeChecks7.B25
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five3200 : run (JointEval.check .five) 3200 4 = true := by decide +kernel
private theorem five3204 : run (JointEval.check .five) 3204 4 = true := by decide +kernel
private theorem five3208 : run (JointEval.check .five) 3208 4 = true := by decide +kernel
private theorem five3212 : run (JointEval.check .five) 3212 4 = true := by decide +kernel
private theorem five3216 : run (JointEval.check .five) 3216 4 = true := by decide +kernel
private theorem five3220 : run (JointEval.check .five) 3220 4 = true := by decide +kernel
private theorem five3224 : run (JointEval.check .five) 3224 4 = true := by decide +kernel
private theorem five3228 : run (JointEval.check .five) 3228 4 = true := by decide +kernel
private theorem five3232 : run (JointEval.check .five) 3232 4 = true := by decide +kernel
private theorem five3236 : run (JointEval.check .five) 3236 4 = true := by decide +kernel
private theorem five3240 : run (JointEval.check .five) 3240 4 = true := by decide +kernel
private theorem five3244 : run (JointEval.check .five) 3244 4 = true := by decide +kernel
private theorem five3248 : run (JointEval.check .five) 3248 4 = true := by decide +kernel
private theorem five3252 : run (JointEval.check .five) 3252 4 = true := by decide +kernel
private theorem five3256 : run (JointEval.check .five) 3256 4 = true := by decide +kernel
private theorem five3260 : run (JointEval.check .five) 3260 4 = true := by decide +kernel
private theorem five3264 : run (JointEval.check .five) 3264 4 = true := by decide +kernel
private theorem five3268 : run (JointEval.check .five) 3268 4 = true := by decide +kernel
private theorem five3272 : run (JointEval.check .five) 3272 4 = true := by decide +kernel
private theorem five3276 : run (JointEval.check .five) 3276 4 = true := by decide +kernel
private theorem five3280 : run (JointEval.check .five) 3280 4 = true := by decide +kernel
private theorem five3284 : run (JointEval.check .five) 3284 4 = true := by decide +kernel
private theorem five3288 : run (JointEval.check .five) 3288 4 = true := by decide +kernel
private theorem five3292 : run (JointEval.check .five) 3292 4 = true := by decide +kernel
private theorem five3296 : run (JointEval.check .five) 3296 4 = true := by decide +kernel
private theorem five3300 : run (JointEval.check .five) 3300 4 = true := by decide +kernel
private theorem five3304 : run (JointEval.check .five) 3304 4 = true := by decide +kernel
private theorem five3308 : run (JointEval.check .five) 3308 4 = true := by decide +kernel
private theorem five3312 : run (JointEval.check .five) 3312 4 = true := by decide +kernel
private theorem five3316 : run (JointEval.check .five) 3316 4 = true := by decide +kernel
private theorem five3320 : run (JointEval.check .five) 3320 4 = true := by decide +kernel
private theorem five3324 : run (JointEval.check .five) 3324 4 = true := by decide +kernel
theorem five : Span (JointEval.check .five) 3200 3328 := (join (join (join (join (join (sound five3200) (sound five3204)) (join (sound five3208) (sound five3212))) (join (join (sound five3216) (sound five3220)) (join (sound five3224) (sound five3228)))) (join (join (join (sound five3232) (sound five3236)) (join (sound five3240) (sound five3244))) (join (join (sound five3248) (sound five3252)) (join (sound five3256) (sound five3260))))) (join (join (join (join (sound five3264) (sound five3268)) (join (sound five3272) (sound five3276))) (join (join (sound five3280) (sound five3284)) (join (sound five3288) (sound five3292)))) (join (join (join (sound five3296) (sound five3300)) (join (sound five3304) (sound five3308))) (join (join (sound five3312) (sound five3316)) (join (sound five3320) (sound five3324))))))
end TuranK4Minus.JointShapeChecks7.B25
