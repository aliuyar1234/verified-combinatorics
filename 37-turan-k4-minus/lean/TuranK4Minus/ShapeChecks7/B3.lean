import TuranK4Minus.ShapeKernel
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B3
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem three288 : run (fastShapeOK .three) 288 4 = true := by decide +kernel
private theorem three292 : run (fastShapeOK .three) 292 4 = true := by decide +kernel
private theorem three296 : run (fastShapeOK .three) 296 4 = true := by decide +kernel
private theorem three300 : run (fastShapeOK .three) 300 4 = true := by decide +kernel
private theorem three304 : run (fastShapeOK .three) 304 4 = true := by decide +kernel
private theorem three308 : run (fastShapeOK .three) 308 4 = true := by decide +kernel
private theorem three312 : run (fastShapeOK .three) 312 4 = true := by decide +kernel
private theorem three316 : run (fastShapeOK .three) 316 4 = true := by decide +kernel
private theorem three320 : run (fastShapeOK .three) 320 4 = true := by decide +kernel
private theorem three324 : run (fastShapeOK .three) 324 4 = true := by decide +kernel
private theorem three328 : run (fastShapeOK .three) 328 4 = true := by decide +kernel
private theorem three332 : run (fastShapeOK .three) 332 4 = true := by decide +kernel
private theorem three336 : run (fastShapeOK .three) 336 4 = true := by decide +kernel
private theorem three340 : run (fastShapeOK .three) 340 4 = true := by decide +kernel
private theorem three344 : run (fastShapeOK .three) 344 4 = true := by decide +kernel
private theorem three348 : run (fastShapeOK .three) 348 4 = true := by decide +kernel
private theorem three352 : run (fastShapeOK .three) 352 4 = true := by decide +kernel
private theorem three356 : run (fastShapeOK .three) 356 4 = true := by decide +kernel
private theorem three360 : run (fastShapeOK .three) 360 4 = true := by decide +kernel
private theorem three364 : run (fastShapeOK .three) 364 4 = true := by decide +kernel
private theorem three368 : run (fastShapeOK .three) 368 4 = true := by decide +kernel
private theorem three372 : run (fastShapeOK .three) 372 4 = true := by decide +kernel
private theorem three376 : run (fastShapeOK .three) 376 4 = true := by decide +kernel
private theorem three380 : run (fastShapeOK .three) 380 4 = true := by decide +kernel
theorem three : Span (fastShapeOK .three) 288 384 := (join (join (join (join (sound three288) (join (sound three292) (sound three296))) (join (sound three300) (join (sound three304) (sound three308)))) (join (join (sound three312) (join (sound three316) (sound three320))) (join (sound three324) (join (sound three328) (sound three332))))) (join (join (join (sound three336) (join (sound three340) (sound three344))) (join (sound three348) (join (sound three352) (sound three356)))) (join (join (sound three360) (join (sound three364) (sound three368))) (join (sound three372) (join (sound three376) (sound three380))))))
private theorem five288 : run (fastShapeOK .five) 288 4 = true := by decide +kernel
private theorem five292 : run (fastShapeOK .five) 292 4 = true := by decide +kernel
private theorem five296 : run (fastShapeOK .five) 296 4 = true := by decide +kernel
private theorem five300 : run (fastShapeOK .five) 300 4 = true := by decide +kernel
private theorem five304 : run (fastShapeOK .five) 304 4 = true := by decide +kernel
private theorem five308 : run (fastShapeOK .five) 308 4 = true := by decide +kernel
private theorem five312 : run (fastShapeOK .five) 312 4 = true := by decide +kernel
private theorem five316 : run (fastShapeOK .five) 316 4 = true := by decide +kernel
private theorem five320 : run (fastShapeOK .five) 320 4 = true := by decide +kernel
private theorem five324 : run (fastShapeOK .five) 324 4 = true := by decide +kernel
private theorem five328 : run (fastShapeOK .five) 328 4 = true := by decide +kernel
private theorem five332 : run (fastShapeOK .five) 332 4 = true := by decide +kernel
private theorem five336 : run (fastShapeOK .five) 336 4 = true := by decide +kernel
private theorem five340 : run (fastShapeOK .five) 340 4 = true := by decide +kernel
private theorem five344 : run (fastShapeOK .five) 344 4 = true := by decide +kernel
private theorem five348 : run (fastShapeOK .five) 348 4 = true := by decide +kernel
private theorem five352 : run (fastShapeOK .five) 352 4 = true := by decide +kernel
private theorem five356 : run (fastShapeOK .five) 356 4 = true := by decide +kernel
private theorem five360 : run (fastShapeOK .five) 360 4 = true := by decide +kernel
private theorem five364 : run (fastShapeOK .five) 364 4 = true := by decide +kernel
private theorem five368 : run (fastShapeOK .five) 368 4 = true := by decide +kernel
private theorem five372 : run (fastShapeOK .five) 372 4 = true := by decide +kernel
private theorem five376 : run (fastShapeOK .five) 376 4 = true := by decide +kernel
private theorem five380 : run (fastShapeOK .five) 380 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 288 384 := (join (join (join (join (sound five288) (join (sound five292) (sound five296))) (join (sound five300) (join (sound five304) (sound five308)))) (join (join (sound five312) (join (sound five316) (sound five320))) (join (sound five324) (join (sound five328) (sound five332))))) (join (join (join (sound five336) (join (sound five340) (sound five344))) (join (sound five348) (join (sound five352) (sound five356)))) (join (join (sound five360) (join (sound five364) (sound five368))) (join (sound five372) (join (sound five376) (sound five380))))))
end TuranK4Minus.ShapeChecks7.B3
