import TuranK4Minus.JointEval
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.JointShapeChecks7.B20
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five2560 : run (JointEval.check .five) 2560 4 = true := by decide +kernel
private theorem five2564 : run (JointEval.check .five) 2564 4 = true := by decide +kernel
private theorem five2568 : run (JointEval.check .five) 2568 4 = true := by decide +kernel
private theorem five2572 : run (JointEval.check .five) 2572 4 = true := by decide +kernel
private theorem five2576 : run (JointEval.check .five) 2576 4 = true := by decide +kernel
private theorem five2580 : run (JointEval.check .five) 2580 4 = true := by decide +kernel
private theorem five2584 : run (JointEval.check .five) 2584 4 = true := by decide +kernel
private theorem five2588 : run (JointEval.check .five) 2588 4 = true := by decide +kernel
private theorem five2592 : run (JointEval.check .five) 2592 4 = true := by decide +kernel
private theorem five2596 : run (JointEval.check .five) 2596 4 = true := by decide +kernel
private theorem five2600 : run (JointEval.check .five) 2600 4 = true := by decide +kernel
private theorem five2604 : run (JointEval.check .five) 2604 4 = true := by decide +kernel
private theorem five2608 : run (JointEval.check .five) 2608 4 = true := by decide +kernel
private theorem five2612 : run (JointEval.check .five) 2612 4 = true := by decide +kernel
private theorem five2616 : run (JointEval.check .five) 2616 4 = true := by decide +kernel
private theorem five2620 : run (JointEval.check .five) 2620 4 = true := by decide +kernel
private theorem five2624 : run (JointEval.check .five) 2624 4 = true := by decide +kernel
private theorem five2628 : run (JointEval.check .five) 2628 4 = true := by decide +kernel
private theorem five2632 : run (JointEval.check .five) 2632 4 = true := by decide +kernel
private theorem five2636 : run (JointEval.check .five) 2636 4 = true := by decide +kernel
private theorem five2640 : run (JointEval.check .five) 2640 4 = true := by decide +kernel
private theorem five2644 : run (JointEval.check .five) 2644 4 = true := by decide +kernel
private theorem five2648 : run (JointEval.check .five) 2648 4 = true := by decide +kernel
private theorem five2652 : run (JointEval.check .five) 2652 4 = true := by decide +kernel
private theorem five2656 : run (JointEval.check .five) 2656 4 = true := by decide +kernel
private theorem five2660 : run (JointEval.check .five) 2660 4 = true := by decide +kernel
private theorem five2664 : run (JointEval.check .five) 2664 4 = true := by decide +kernel
private theorem five2668 : run (JointEval.check .five) 2668 4 = true := by decide +kernel
private theorem five2672 : run (JointEval.check .five) 2672 4 = true := by decide +kernel
private theorem five2676 : run (JointEval.check .five) 2676 4 = true := by decide +kernel
private theorem five2680 : run (JointEval.check .five) 2680 4 = true := by decide +kernel
private theorem five2684 : run (JointEval.check .five) 2684 4 = true := by decide +kernel
theorem five : Span (JointEval.check .five) 2560 2688 := (join (join (join (join (join (sound five2560) (sound five2564)) (join (sound five2568) (sound five2572))) (join (join (sound five2576) (sound five2580)) (join (sound five2584) (sound five2588)))) (join (join (join (sound five2592) (sound five2596)) (join (sound five2600) (sound five2604))) (join (join (sound five2608) (sound five2612)) (join (sound five2616) (sound five2620))))) (join (join (join (join (sound five2624) (sound five2628)) (join (sound five2632) (sound five2636))) (join (join (sound five2640) (sound five2644)) (join (sound five2648) (sound five2652)))) (join (join (join (sound five2656) (sound five2660)) (join (sound five2664) (sound five2668))) (join (join (sound five2672) (sound five2676)) (join (sound five2680) (sound five2684))))))
end TuranK4Minus.JointShapeChecks7.B20
