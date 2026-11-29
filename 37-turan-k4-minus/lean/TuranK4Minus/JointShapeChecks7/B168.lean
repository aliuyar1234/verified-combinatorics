import TuranK4Minus.JointEval
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.JointShapeChecks7.B168
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five21504 : run (JointEval.check .five) 21504 4 = true := by decide +kernel
private theorem five21508 : run (JointEval.check .five) 21508 4 = true := by decide +kernel
private theorem five21512 : run (JointEval.check .five) 21512 4 = true := by decide +kernel
private theorem five21516 : run (JointEval.check .five) 21516 4 = true := by decide +kernel
private theorem five21520 : run (JointEval.check .five) 21520 4 = true := by decide +kernel
private theorem five21524 : run (JointEval.check .five) 21524 4 = true := by decide +kernel
private theorem five21528 : run (JointEval.check .five) 21528 4 = true := by decide +kernel
private theorem five21532 : run (JointEval.check .five) 21532 4 = true := by decide +kernel
private theorem five21536 : run (JointEval.check .five) 21536 4 = true := by decide +kernel
private theorem five21540 : run (JointEval.check .five) 21540 4 = true := by decide +kernel
private theorem five21544 : run (JointEval.check .five) 21544 4 = true := by decide +kernel
private theorem five21548 : run (JointEval.check .five) 21548 4 = true := by decide +kernel
private theorem five21552 : run (JointEval.check .five) 21552 4 = true := by decide +kernel
private theorem five21556 : run (JointEval.check .five) 21556 4 = true := by decide +kernel
private theorem five21560 : run (JointEval.check .five) 21560 4 = true := by decide +kernel
private theorem five21564 : run (JointEval.check .five) 21564 4 = true := by decide +kernel
private theorem five21568 : run (JointEval.check .five) 21568 4 = true := by decide +kernel
private theorem five21572 : run (JointEval.check .five) 21572 4 = true := by decide +kernel
private theorem five21576 : run (JointEval.check .five) 21576 4 = true := by decide +kernel
private theorem five21580 : run (JointEval.check .five) 21580 4 = true := by decide +kernel
private theorem five21584 : run (JointEval.check .five) 21584 4 = true := by decide +kernel
private theorem five21588 : run (JointEval.check .five) 21588 4 = true := by decide +kernel
private theorem five21592 : run (JointEval.check .five) 21592 4 = true := by decide +kernel
private theorem five21596 : run (JointEval.check .five) 21596 4 = true := by decide +kernel
private theorem five21600 : run (JointEval.check .five) 21600 4 = true := by decide +kernel
private theorem five21604 : run (JointEval.check .five) 21604 4 = true := by decide +kernel
private theorem five21608 : run (JointEval.check .five) 21608 4 = true := by decide +kernel
private theorem five21612 : run (JointEval.check .five) 21612 4 = true := by decide +kernel
private theorem five21616 : run (JointEval.check .five) 21616 4 = true := by decide +kernel
private theorem five21620 : run (JointEval.check .five) 21620 4 = true := by decide +kernel
private theorem five21624 : run (JointEval.check .five) 21624 4 = true := by decide +kernel
private theorem five21628 : run (JointEval.check .five) 21628 4 = true := by decide +kernel
theorem five : Span (JointEval.check .five) 21504 21632 := (join (join (join (join (join (sound five21504) (sound five21508)) (join (sound five21512) (sound five21516))) (join (join (sound five21520) (sound five21524)) (join (sound five21528) (sound five21532)))) (join (join (join (sound five21536) (sound five21540)) (join (sound five21544) (sound five21548))) (join (join (sound five21552) (sound five21556)) (join (sound five21560) (sound five21564))))) (join (join (join (join (sound five21568) (sound five21572)) (join (sound five21576) (sound five21580))) (join (join (sound five21584) (sound five21588)) (join (sound five21592) (sound five21596)))) (join (join (join (sound five21600) (sound five21604)) (join (sound five21608) (sound five21612))) (join (join (sound five21616) (sound five21620)) (join (sound five21624) (sound five21628))))))
end TuranK4Minus.JointShapeChecks7.B168
