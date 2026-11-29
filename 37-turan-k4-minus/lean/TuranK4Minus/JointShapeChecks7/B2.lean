import TuranK4Minus.JointEval
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.JointShapeChecks7.B2
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem three256 : run (JointEval.check .three) 256 4 = true := by decide +kernel
private theorem three260 : run (JointEval.check .three) 260 4 = true := by decide +kernel
private theorem three264 : run (JointEval.check .three) 264 4 = true := by decide +kernel
private theorem three268 : run (JointEval.check .three) 268 4 = true := by decide +kernel
private theorem three272 : run (JointEval.check .three) 272 4 = true := by decide +kernel
private theorem three276 : run (JointEval.check .three) 276 4 = true := by decide +kernel
private theorem three280 : run (JointEval.check .three) 280 4 = true := by decide +kernel
private theorem three284 : run (JointEval.check .three) 284 4 = true := by decide +kernel
private theorem three288 : run (JointEval.check .three) 288 4 = true := by decide +kernel
private theorem three292 : run (JointEval.check .three) 292 4 = true := by decide +kernel
private theorem three296 : run (JointEval.check .three) 296 4 = true := by decide +kernel
private theorem three300 : run (JointEval.check .three) 300 4 = true := by decide +kernel
private theorem three304 : run (JointEval.check .three) 304 4 = true := by decide +kernel
private theorem three308 : run (JointEval.check .three) 308 4 = true := by decide +kernel
private theorem three312 : run (JointEval.check .three) 312 4 = true := by decide +kernel
private theorem three316 : run (JointEval.check .three) 316 4 = true := by decide +kernel
private theorem three320 : run (JointEval.check .three) 320 4 = true := by decide +kernel
private theorem three324 : run (JointEval.check .three) 324 4 = true := by decide +kernel
private theorem three328 : run (JointEval.check .three) 328 4 = true := by decide +kernel
private theorem three332 : run (JointEval.check .three) 332 4 = true := by decide +kernel
private theorem three336 : run (JointEval.check .three) 336 4 = true := by decide +kernel
private theorem three340 : run (JointEval.check .three) 340 4 = true := by decide +kernel
private theorem three344 : run (JointEval.check .three) 344 4 = true := by decide +kernel
private theorem three348 : run (JointEval.check .three) 348 4 = true := by decide +kernel
private theorem three352 : run (JointEval.check .three) 352 4 = true := by decide +kernel
private theorem three356 : run (JointEval.check .three) 356 4 = true := by decide +kernel
private theorem three360 : run (JointEval.check .three) 360 4 = true := by decide +kernel
private theorem three364 : run (JointEval.check .three) 364 4 = true := by decide +kernel
private theorem three368 : run (JointEval.check .three) 368 4 = true := by decide +kernel
private theorem three372 : run (JointEval.check .three) 372 4 = true := by decide +kernel
private theorem three376 : run (JointEval.check .three) 376 4 = true := by decide +kernel
private theorem three380 : run (JointEval.check .three) 380 4 = true := by decide +kernel
theorem three : Span (JointEval.check .three) 256 384 := (join (join (join (join (join (sound three256) (sound three260)) (join (sound three264) (sound three268))) (join (join (sound three272) (sound three276)) (join (sound three280) (sound three284)))) (join (join (join (sound three288) (sound three292)) (join (sound three296) (sound three300))) (join (join (sound three304) (sound three308)) (join (sound three312) (sound three316))))) (join (join (join (join (sound three320) (sound three324)) (join (sound three328) (sound three332))) (join (join (sound three336) (sound three340)) (join (sound three344) (sound three348)))) (join (join (join (sound three352) (sound three356)) (join (sound three360) (sound three364))) (join (join (sound three368) (sound three372)) (join (sound three376) (sound three380))))))
private theorem five256 : run (JointEval.check .five) 256 4 = true := by decide +kernel
private theorem five260 : run (JointEval.check .five) 260 4 = true := by decide +kernel
private theorem five264 : run (JointEval.check .five) 264 4 = true := by decide +kernel
private theorem five268 : run (JointEval.check .five) 268 4 = true := by decide +kernel
private theorem five272 : run (JointEval.check .five) 272 4 = true := by decide +kernel
private theorem five276 : run (JointEval.check .five) 276 4 = true := by decide +kernel
private theorem five280 : run (JointEval.check .five) 280 4 = true := by decide +kernel
private theorem five284 : run (JointEval.check .five) 284 4 = true := by decide +kernel
private theorem five288 : run (JointEval.check .five) 288 4 = true := by decide +kernel
private theorem five292 : run (JointEval.check .five) 292 4 = true := by decide +kernel
private theorem five296 : run (JointEval.check .five) 296 4 = true := by decide +kernel
private theorem five300 : run (JointEval.check .five) 300 4 = true := by decide +kernel
private theorem five304 : run (JointEval.check .five) 304 4 = true := by decide +kernel
private theorem five308 : run (JointEval.check .five) 308 4 = true := by decide +kernel
private theorem five312 : run (JointEval.check .five) 312 4 = true := by decide +kernel
private theorem five316 : run (JointEval.check .five) 316 4 = true := by decide +kernel
private theorem five320 : run (JointEval.check .five) 320 4 = true := by decide +kernel
private theorem five324 : run (JointEval.check .five) 324 4 = true := by decide +kernel
private theorem five328 : run (JointEval.check .five) 328 4 = true := by decide +kernel
private theorem five332 : run (JointEval.check .five) 332 4 = true := by decide +kernel
private theorem five336 : run (JointEval.check .five) 336 4 = true := by decide +kernel
private theorem five340 : run (JointEval.check .five) 340 4 = true := by decide +kernel
private theorem five344 : run (JointEval.check .five) 344 4 = true := by decide +kernel
private theorem five348 : run (JointEval.check .five) 348 4 = true := by decide +kernel
private theorem five352 : run (JointEval.check .five) 352 4 = true := by decide +kernel
private theorem five356 : run (JointEval.check .five) 356 4 = true := by decide +kernel
private theorem five360 : run (JointEval.check .five) 360 4 = true := by decide +kernel
private theorem five364 : run (JointEval.check .five) 364 4 = true := by decide +kernel
private theorem five368 : run (JointEval.check .five) 368 4 = true := by decide +kernel
private theorem five372 : run (JointEval.check .five) 372 4 = true := by decide +kernel
private theorem five376 : run (JointEval.check .five) 376 4 = true := by decide +kernel
private theorem five380 : run (JointEval.check .five) 380 4 = true := by decide +kernel
theorem five : Span (JointEval.check .five) 256 384 := (join (join (join (join (join (sound five256) (sound five260)) (join (sound five264) (sound five268))) (join (join (sound five272) (sound five276)) (join (sound five280) (sound five284)))) (join (join (join (sound five288) (sound five292)) (join (sound five296) (sound five300))) (join (join (sound five304) (sound five308)) (join (sound five312) (sound five316))))) (join (join (join (join (sound five320) (sound five324)) (join (sound five328) (sound five332))) (join (join (sound five336) (sound five340)) (join (sound five344) (sound five348)))) (join (join (join (sound five352) (sound five356)) (join (sound five360) (sound five364))) (join (join (sound five368) (sound five372)) (join (sound five376) (sound five380))))))
end TuranK4Minus.JointShapeChecks7.B2
