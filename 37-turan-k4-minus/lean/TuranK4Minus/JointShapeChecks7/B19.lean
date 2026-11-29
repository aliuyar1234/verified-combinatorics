import TuranK4Minus.JointEval
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.JointShapeChecks7.B19
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five2432 : run (JointEval.check .five) 2432 4 = true := by decide +kernel
private theorem five2436 : run (JointEval.check .five) 2436 4 = true := by decide +kernel
private theorem five2440 : run (JointEval.check .five) 2440 4 = true := by decide +kernel
private theorem five2444 : run (JointEval.check .five) 2444 4 = true := by decide +kernel
private theorem five2448 : run (JointEval.check .five) 2448 4 = true := by decide +kernel
private theorem five2452 : run (JointEval.check .five) 2452 4 = true := by decide +kernel
private theorem five2456 : run (JointEval.check .five) 2456 4 = true := by decide +kernel
private theorem five2460 : run (JointEval.check .five) 2460 4 = true := by decide +kernel
private theorem five2464 : run (JointEval.check .five) 2464 4 = true := by decide +kernel
private theorem five2468 : run (JointEval.check .five) 2468 4 = true := by decide +kernel
private theorem five2472 : run (JointEval.check .five) 2472 4 = true := by decide +kernel
private theorem five2476 : run (JointEval.check .five) 2476 4 = true := by decide +kernel
private theorem five2480 : run (JointEval.check .five) 2480 4 = true := by decide +kernel
private theorem five2484 : run (JointEval.check .five) 2484 4 = true := by decide +kernel
private theorem five2488 : run (JointEval.check .five) 2488 4 = true := by decide +kernel
private theorem five2492 : run (JointEval.check .five) 2492 4 = true := by decide +kernel
private theorem five2496 : run (JointEval.check .five) 2496 4 = true := by decide +kernel
private theorem five2500 : run (JointEval.check .five) 2500 4 = true := by decide +kernel
private theorem five2504 : run (JointEval.check .five) 2504 4 = true := by decide +kernel
private theorem five2508 : run (JointEval.check .five) 2508 4 = true := by decide +kernel
private theorem five2512 : run (JointEval.check .five) 2512 4 = true := by decide +kernel
private theorem five2516 : run (JointEval.check .five) 2516 4 = true := by decide +kernel
private theorem five2520 : run (JointEval.check .five) 2520 4 = true := by decide +kernel
private theorem five2524 : run (JointEval.check .five) 2524 4 = true := by decide +kernel
private theorem five2528 : run (JointEval.check .five) 2528 4 = true := by decide +kernel
private theorem five2532 : run (JointEval.check .five) 2532 4 = true := by decide +kernel
private theorem five2536 : run (JointEval.check .five) 2536 4 = true := by decide +kernel
private theorem five2540 : run (JointEval.check .five) 2540 4 = true := by decide +kernel
private theorem five2544 : run (JointEval.check .five) 2544 4 = true := by decide +kernel
private theorem five2548 : run (JointEval.check .five) 2548 4 = true := by decide +kernel
private theorem five2552 : run (JointEval.check .five) 2552 4 = true := by decide +kernel
private theorem five2556 : run (JointEval.check .five) 2556 4 = true := by decide +kernel
theorem five : Span (JointEval.check .five) 2432 2560 := (join (join (join (join (join (sound five2432) (sound five2436)) (join (sound five2440) (sound five2444))) (join (join (sound five2448) (sound five2452)) (join (sound five2456) (sound five2460)))) (join (join (join (sound five2464) (sound five2468)) (join (sound five2472) (sound five2476))) (join (join (sound five2480) (sound five2484)) (join (sound five2488) (sound five2492))))) (join (join (join (join (sound five2496) (sound five2500)) (join (sound five2504) (sound five2508))) (join (join (sound five2512) (sound five2516)) (join (sound five2520) (sound five2524)))) (join (join (join (sound five2528) (sound five2532)) (join (sound five2536) (sound five2540))) (join (join (sound five2544) (sound five2548)) (join (sound five2552) (sound five2556))))))
end TuranK4Minus.JointShapeChecks7.B19
