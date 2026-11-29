import TuranK4Minus.JointEval
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.JointShapeChecks7.B121
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five15488 : run (JointEval.check .five) 15488 4 = true := by decide +kernel
private theorem five15492 : run (JointEval.check .five) 15492 4 = true := by decide +kernel
private theorem five15496 : run (JointEval.check .five) 15496 4 = true := by decide +kernel
private theorem five15500 : run (JointEval.check .five) 15500 4 = true := by decide +kernel
private theorem five15504 : run (JointEval.check .five) 15504 4 = true := by decide +kernel
private theorem five15508 : run (JointEval.check .five) 15508 4 = true := by decide +kernel
private theorem five15512 : run (JointEval.check .five) 15512 4 = true := by decide +kernel
private theorem five15516 : run (JointEval.check .five) 15516 4 = true := by decide +kernel
private theorem five15520 : run (JointEval.check .five) 15520 4 = true := by decide +kernel
private theorem five15524 : run (JointEval.check .five) 15524 4 = true := by decide +kernel
private theorem five15528 : run (JointEval.check .five) 15528 4 = true := by decide +kernel
private theorem five15532 : run (JointEval.check .five) 15532 4 = true := by decide +kernel
private theorem five15536 : run (JointEval.check .five) 15536 4 = true := by decide +kernel
private theorem five15540 : run (JointEval.check .five) 15540 4 = true := by decide +kernel
private theorem five15544 : run (JointEval.check .five) 15544 4 = true := by decide +kernel
private theorem five15548 : run (JointEval.check .five) 15548 4 = true := by decide +kernel
private theorem five15552 : run (JointEval.check .five) 15552 4 = true := by decide +kernel
private theorem five15556 : run (JointEval.check .five) 15556 4 = true := by decide +kernel
private theorem five15560 : run (JointEval.check .five) 15560 4 = true := by decide +kernel
private theorem five15564 : run (JointEval.check .five) 15564 4 = true := by decide +kernel
private theorem five15568 : run (JointEval.check .five) 15568 4 = true := by decide +kernel
private theorem five15572 : run (JointEval.check .five) 15572 4 = true := by decide +kernel
private theorem five15576 : run (JointEval.check .five) 15576 4 = true := by decide +kernel
private theorem five15580 : run (JointEval.check .five) 15580 4 = true := by decide +kernel
private theorem five15584 : run (JointEval.check .five) 15584 4 = true := by decide +kernel
private theorem five15588 : run (JointEval.check .five) 15588 4 = true := by decide +kernel
private theorem five15592 : run (JointEval.check .five) 15592 4 = true := by decide +kernel
private theorem five15596 : run (JointEval.check .five) 15596 4 = true := by decide +kernel
private theorem five15600 : run (JointEval.check .five) 15600 4 = true := by decide +kernel
private theorem five15604 : run (JointEval.check .five) 15604 4 = true := by decide +kernel
private theorem five15608 : run (JointEval.check .five) 15608 4 = true := by decide +kernel
private theorem five15612 : run (JointEval.check .five) 15612 4 = true := by decide +kernel
theorem five : Span (JointEval.check .five) 15488 15616 := (join (join (join (join (join (sound five15488) (sound five15492)) (join (sound five15496) (sound five15500))) (join (join (sound five15504) (sound five15508)) (join (sound five15512) (sound five15516)))) (join (join (join (sound five15520) (sound five15524)) (join (sound five15528) (sound five15532))) (join (join (sound five15536) (sound five15540)) (join (sound five15544) (sound five15548))))) (join (join (join (join (sound five15552) (sound five15556)) (join (sound five15560) (sound five15564))) (join (join (sound five15568) (sound five15572)) (join (sound five15576) (sound five15580)))) (join (join (join (sound five15584) (sound five15588)) (join (sound five15592) (sound five15596))) (join (join (sound five15600) (sound five15604)) (join (sound five15608) (sound five15612))))))
end TuranK4Minus.JointShapeChecks7.B121
