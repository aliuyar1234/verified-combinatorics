import TuranK4Minus.JointEval
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.JointShapeChecks7.B90
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five11520 : run (JointEval.check .five) 11520 4 = true := by decide +kernel
private theorem five11524 : run (JointEval.check .five) 11524 4 = true := by decide +kernel
private theorem five11528 : run (JointEval.check .five) 11528 4 = true := by decide +kernel
private theorem five11532 : run (JointEval.check .five) 11532 4 = true := by decide +kernel
private theorem five11536 : run (JointEval.check .five) 11536 4 = true := by decide +kernel
private theorem five11540 : run (JointEval.check .five) 11540 4 = true := by decide +kernel
private theorem five11544 : run (JointEval.check .five) 11544 4 = true := by decide +kernel
private theorem five11548 : run (JointEval.check .five) 11548 4 = true := by decide +kernel
private theorem five11552 : run (JointEval.check .five) 11552 4 = true := by decide +kernel
private theorem five11556 : run (JointEval.check .five) 11556 4 = true := by decide +kernel
private theorem five11560 : run (JointEval.check .five) 11560 4 = true := by decide +kernel
private theorem five11564 : run (JointEval.check .five) 11564 4 = true := by decide +kernel
private theorem five11568 : run (JointEval.check .five) 11568 4 = true := by decide +kernel
private theorem five11572 : run (JointEval.check .five) 11572 4 = true := by decide +kernel
private theorem five11576 : run (JointEval.check .five) 11576 4 = true := by decide +kernel
private theorem five11580 : run (JointEval.check .five) 11580 4 = true := by decide +kernel
private theorem five11584 : run (JointEval.check .five) 11584 4 = true := by decide +kernel
private theorem five11588 : run (JointEval.check .five) 11588 4 = true := by decide +kernel
private theorem five11592 : run (JointEval.check .five) 11592 4 = true := by decide +kernel
private theorem five11596 : run (JointEval.check .five) 11596 4 = true := by decide +kernel
private theorem five11600 : run (JointEval.check .five) 11600 4 = true := by decide +kernel
private theorem five11604 : run (JointEval.check .five) 11604 4 = true := by decide +kernel
private theorem five11608 : run (JointEval.check .five) 11608 4 = true := by decide +kernel
private theorem five11612 : run (JointEval.check .five) 11612 4 = true := by decide +kernel
private theorem five11616 : run (JointEval.check .five) 11616 4 = true := by decide +kernel
private theorem five11620 : run (JointEval.check .five) 11620 4 = true := by decide +kernel
private theorem five11624 : run (JointEval.check .five) 11624 4 = true := by decide +kernel
private theorem five11628 : run (JointEval.check .five) 11628 4 = true := by decide +kernel
private theorem five11632 : run (JointEval.check .five) 11632 4 = true := by decide +kernel
private theorem five11636 : run (JointEval.check .five) 11636 4 = true := by decide +kernel
private theorem five11640 : run (JointEval.check .five) 11640 4 = true := by decide +kernel
private theorem five11644 : run (JointEval.check .five) 11644 4 = true := by decide +kernel
theorem five : Span (JointEval.check .five) 11520 11648 := (join (join (join (join (join (sound five11520) (sound five11524)) (join (sound five11528) (sound five11532))) (join (join (sound five11536) (sound five11540)) (join (sound five11544) (sound five11548)))) (join (join (join (sound five11552) (sound five11556)) (join (sound five11560) (sound five11564))) (join (join (sound five11568) (sound five11572)) (join (sound five11576) (sound five11580))))) (join (join (join (join (sound five11584) (sound five11588)) (join (sound five11592) (sound five11596))) (join (join (sound five11600) (sound five11604)) (join (sound five11608) (sound five11612)))) (join (join (join (sound five11616) (sound five11620)) (join (sound five11624) (sound five11628))) (join (join (sound five11632) (sound five11636)) (join (sound five11640) (sound five11644))))))
end TuranK4Minus.JointShapeChecks7.B90
