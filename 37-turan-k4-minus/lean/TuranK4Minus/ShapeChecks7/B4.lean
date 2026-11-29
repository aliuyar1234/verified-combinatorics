import TuranK4Minus.ShapeKernel
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B4
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem three384 : run (fastShapeOK .three) 384 4 = true := by decide +kernel
private theorem three388 : run (fastShapeOK .three) 388 4 = true := by decide +kernel
private theorem three392 : run (fastShapeOK .three) 392 4 = true := by decide +kernel
private theorem three396 : run (fastShapeOK .three) 396 4 = true := by decide +kernel
private theorem three400 : run (fastShapeOK .three) 400 4 = true := by decide +kernel
private theorem three404 : run (fastShapeOK .three) 404 4 = true := by decide +kernel
private theorem three408 : run (fastShapeOK .three) 408 4 = true := by decide +kernel
private theorem three412 : run (fastShapeOK .three) 412 4 = true := by decide +kernel
private theorem three416 : run (fastShapeOK .three) 416 4 = true := by decide +kernel
private theorem three420 : run (fastShapeOK .three) 420 4 = true := by decide +kernel
private theorem three424 : run (fastShapeOK .three) 424 4 = true := by decide +kernel
private theorem three428 : run (fastShapeOK .three) 428 4 = true := by decide +kernel
private theorem three432 : run (fastShapeOK .three) 432 4 = true := by decide +kernel
private theorem three436 : run (fastShapeOK .three) 436 4 = true := by decide +kernel
private theorem three440 : run (fastShapeOK .three) 440 4 = true := by decide +kernel
private theorem three444 : run (fastShapeOK .three) 444 4 = true := by decide +kernel
private theorem three448 : run (fastShapeOK .three) 448 4 = true := by decide +kernel
private theorem three452 : run (fastShapeOK .three) 452 4 = true := by decide +kernel
private theorem three456 : run (fastShapeOK .three) 456 4 = true := by decide +kernel
private theorem three460 : run (fastShapeOK .three) 460 4 = true := by decide +kernel
private theorem three464 : run (fastShapeOK .three) 464 4 = true := by decide +kernel
private theorem three468 : run (fastShapeOK .three) 468 4 = true := by decide +kernel
private theorem three472 : run (fastShapeOK .three) 472 4 = true := by decide +kernel
private theorem three476 : run (fastShapeOK .three) 476 4 = true := by decide +kernel
theorem three : Span (fastShapeOK .three) 384 480 := (join (join (join (join (sound three384) (join (sound three388) (sound three392))) (join (sound three396) (join (sound three400) (sound three404)))) (join (join (sound three408) (join (sound three412) (sound three416))) (join (sound three420) (join (sound three424) (sound three428))))) (join (join (join (sound three432) (join (sound three436) (sound three440))) (join (sound three444) (join (sound three448) (sound three452)))) (join (join (sound three456) (join (sound three460) (sound three464))) (join (sound three468) (join (sound three472) (sound three476))))))
private theorem five384 : run (fastShapeOK .five) 384 4 = true := by decide +kernel
private theorem five388 : run (fastShapeOK .five) 388 4 = true := by decide +kernel
private theorem five392 : run (fastShapeOK .five) 392 4 = true := by decide +kernel
private theorem five396 : run (fastShapeOK .five) 396 4 = true := by decide +kernel
private theorem five400 : run (fastShapeOK .five) 400 4 = true := by decide +kernel
private theorem five404 : run (fastShapeOK .five) 404 4 = true := by decide +kernel
private theorem five408 : run (fastShapeOK .five) 408 4 = true := by decide +kernel
private theorem five412 : run (fastShapeOK .five) 412 4 = true := by decide +kernel
private theorem five416 : run (fastShapeOK .five) 416 4 = true := by decide +kernel
private theorem five420 : run (fastShapeOK .five) 420 4 = true := by decide +kernel
private theorem five424 : run (fastShapeOK .five) 424 4 = true := by decide +kernel
private theorem five428 : run (fastShapeOK .five) 428 4 = true := by decide +kernel
private theorem five432 : run (fastShapeOK .five) 432 4 = true := by decide +kernel
private theorem five436 : run (fastShapeOK .five) 436 4 = true := by decide +kernel
private theorem five440 : run (fastShapeOK .five) 440 4 = true := by decide +kernel
private theorem five444 : run (fastShapeOK .five) 444 4 = true := by decide +kernel
private theorem five448 : run (fastShapeOK .five) 448 4 = true := by decide +kernel
private theorem five452 : run (fastShapeOK .five) 452 4 = true := by decide +kernel
private theorem five456 : run (fastShapeOK .five) 456 4 = true := by decide +kernel
private theorem five460 : run (fastShapeOK .five) 460 4 = true := by decide +kernel
private theorem five464 : run (fastShapeOK .five) 464 4 = true := by decide +kernel
private theorem five468 : run (fastShapeOK .five) 468 4 = true := by decide +kernel
private theorem five472 : run (fastShapeOK .five) 472 4 = true := by decide +kernel
private theorem five476 : run (fastShapeOK .five) 476 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 384 480 := (join (join (join (join (sound five384) (join (sound five388) (sound five392))) (join (sound five396) (join (sound five400) (sound five404)))) (join (join (sound five408) (join (sound five412) (sound five416))) (join (sound five420) (join (sound five424) (sound five428))))) (join (join (join (sound five432) (join (sound five436) (sound five440))) (join (sound five444) (join (sound five448) (sound five452)))) (join (join (sound five456) (join (sound five460) (sound five464))) (join (sound five468) (join (sound five472) (sound five476))))))
end TuranK4Minus.ShapeChecks7.B4
