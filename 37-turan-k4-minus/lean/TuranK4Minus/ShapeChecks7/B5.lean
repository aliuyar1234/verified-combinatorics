import TuranK4Minus.ShapeKernel
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B5
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem three480 : run (fastShapeOK .three) 480 4 = true := by decide +kernel
private theorem three484 : run (fastShapeOK .three) 484 4 = true := by decide +kernel
private theorem three488 : run (fastShapeOK .three) 488 4 = true := by decide +kernel
private theorem three492 : run (fastShapeOK .three) 492 4 = true := by decide +kernel
private theorem three496 : run (fastShapeOK .three) 496 4 = true := by decide +kernel
private theorem three500 : run (fastShapeOK .three) 500 4 = true := by decide +kernel
private theorem three504 : run (fastShapeOK .three) 504 4 = true := by decide +kernel
private theorem three508 : run (fastShapeOK .three) 508 4 = true := by decide +kernel
private theorem three512 : run (fastShapeOK .three) 512 4 = true := by decide +kernel
private theorem three516 : run (fastShapeOK .three) 516 4 = true := by decide +kernel
private theorem three520 : run (fastShapeOK .three) 520 4 = true := by decide +kernel
private theorem three524 : run (fastShapeOK .three) 524 4 = true := by decide +kernel
private theorem three528 : run (fastShapeOK .three) 528 4 = true := by decide +kernel
private theorem three532 : run (fastShapeOK .three) 532 4 = true := by decide +kernel
private theorem three536 : run (fastShapeOK .three) 536 4 = true := by decide +kernel
private theorem three540 : run (fastShapeOK .three) 540 4 = true := by decide +kernel
private theorem three544 : run (fastShapeOK .three) 544 4 = true := by decide +kernel
private theorem three548 : run (fastShapeOK .three) 548 4 = true := by decide +kernel
private theorem three552 : run (fastShapeOK .three) 552 4 = true := by decide +kernel
private theorem three556 : run (fastShapeOK .three) 556 4 = true := by decide +kernel
private theorem three560 : run (fastShapeOK .three) 560 4 = true := by decide +kernel
private theorem three564 : run (fastShapeOK .three) 564 4 = true := by decide +kernel
private theorem three568 : run (fastShapeOK .three) 568 4 = true := by decide +kernel
private theorem three572 : run (fastShapeOK .three) 572 4 = true := by decide +kernel
theorem three : Span (fastShapeOK .three) 480 576 := (join (join (join (join (sound three480) (join (sound three484) (sound three488))) (join (sound three492) (join (sound three496) (sound three500)))) (join (join (sound three504) (join (sound three508) (sound three512))) (join (sound three516) (join (sound three520) (sound three524))))) (join (join (join (sound three528) (join (sound three532) (sound three536))) (join (sound three540) (join (sound three544) (sound three548)))) (join (join (sound three552) (join (sound three556) (sound three560))) (join (sound three564) (join (sound three568) (sound three572))))))
private theorem five480 : run (fastShapeOK .five) 480 4 = true := by decide +kernel
private theorem five484 : run (fastShapeOK .five) 484 4 = true := by decide +kernel
private theorem five488 : run (fastShapeOK .five) 488 4 = true := by decide +kernel
private theorem five492 : run (fastShapeOK .five) 492 4 = true := by decide +kernel
private theorem five496 : run (fastShapeOK .five) 496 4 = true := by decide +kernel
private theorem five500 : run (fastShapeOK .five) 500 4 = true := by decide +kernel
private theorem five504 : run (fastShapeOK .five) 504 4 = true := by decide +kernel
private theorem five508 : run (fastShapeOK .five) 508 4 = true := by decide +kernel
private theorem five512 : run (fastShapeOK .five) 512 4 = true := by decide +kernel
private theorem five516 : run (fastShapeOK .five) 516 4 = true := by decide +kernel
private theorem five520 : run (fastShapeOK .five) 520 4 = true := by decide +kernel
private theorem five524 : run (fastShapeOK .five) 524 4 = true := by decide +kernel
private theorem five528 : run (fastShapeOK .five) 528 4 = true := by decide +kernel
private theorem five532 : run (fastShapeOK .five) 532 4 = true := by decide +kernel
private theorem five536 : run (fastShapeOK .five) 536 4 = true := by decide +kernel
private theorem five540 : run (fastShapeOK .five) 540 4 = true := by decide +kernel
private theorem five544 : run (fastShapeOK .five) 544 4 = true := by decide +kernel
private theorem five548 : run (fastShapeOK .five) 548 4 = true := by decide +kernel
private theorem five552 : run (fastShapeOK .five) 552 4 = true := by decide +kernel
private theorem five556 : run (fastShapeOK .five) 556 4 = true := by decide +kernel
private theorem five560 : run (fastShapeOK .five) 560 4 = true := by decide +kernel
private theorem five564 : run (fastShapeOK .five) 564 4 = true := by decide +kernel
private theorem five568 : run (fastShapeOK .five) 568 4 = true := by decide +kernel
private theorem five572 : run (fastShapeOK .five) 572 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 480 576 := (join (join (join (join (sound five480) (join (sound five484) (sound five488))) (join (sound five492) (join (sound five496) (sound five500)))) (join (join (sound five504) (join (sound five508) (sound five512))) (join (sound five516) (join (sound five520) (sound five524))))) (join (join (join (sound five528) (join (sound five532) (sound five536))) (join (sound five540) (join (sound five544) (sound five548)))) (join (join (sound five552) (join (sound five556) (sound five560))) (join (sound five564) (join (sound five568) (sound five572))))))
end TuranK4Minus.ShapeChecks7.B5
