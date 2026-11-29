import TuranK4Minus.JointEval
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.JointShapeChecks7.B175
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five22400 : run (JointEval.check .five) 22400 4 = true := by decide +kernel
private theorem five22404 : run (JointEval.check .five) 22404 4 = true := by decide +kernel
private theorem five22408 : run (JointEval.check .five) 22408 4 = true := by decide +kernel
private theorem five22412 : run (JointEval.check .five) 22412 4 = true := by decide +kernel
private theorem five22416 : run (JointEval.check .five) 22416 4 = true := by decide +kernel
private theorem five22420 : run (JointEval.check .five) 22420 4 = true := by decide +kernel
private theorem five22424 : run (JointEval.check .five) 22424 4 = true := by decide +kernel
private theorem five22428 : run (JointEval.check .five) 22428 4 = true := by decide +kernel
private theorem five22432 : run (JointEval.check .five) 22432 4 = true := by decide +kernel
private theorem five22436 : run (JointEval.check .five) 22436 4 = true := by decide +kernel
private theorem five22440 : run (JointEval.check .five) 22440 4 = true := by decide +kernel
private theorem five22444 : run (JointEval.check .five) 22444 4 = true := by decide +kernel
private theorem five22448 : run (JointEval.check .five) 22448 4 = true := by decide +kernel
private theorem five22452 : run (JointEval.check .five) 22452 4 = true := by decide +kernel
private theorem five22456 : run (JointEval.check .five) 22456 4 = true := by decide +kernel
private theorem five22460 : run (JointEval.check .five) 22460 4 = true := by decide +kernel
private theorem five22464 : run (JointEval.check .five) 22464 4 = true := by decide +kernel
private theorem five22468 : run (JointEval.check .five) 22468 4 = true := by decide +kernel
private theorem five22472 : run (JointEval.check .five) 22472 4 = true := by decide +kernel
private theorem five22476 : run (JointEval.check .five) 22476 4 = true := by decide +kernel
private theorem five22480 : run (JointEval.check .five) 22480 4 = true := by decide +kernel
private theorem five22484 : run (JointEval.check .five) 22484 4 = true := by decide +kernel
private theorem five22488 : run (JointEval.check .five) 22488 4 = true := by decide +kernel
private theorem five22492 : run (JointEval.check .five) 22492 4 = true := by decide +kernel
private theorem five22496 : run (JointEval.check .five) 22496 4 = true := by decide +kernel
private theorem five22500 : run (JointEval.check .five) 22500 4 = true := by decide +kernel
private theorem five22504 : run (JointEval.check .five) 22504 4 = true := by decide +kernel
private theorem five22508 : run (JointEval.check .five) 22508 4 = true := by decide +kernel
private theorem five22512 : run (JointEval.check .five) 22512 4 = true := by decide +kernel
private theorem five22516 : run (JointEval.check .five) 22516 4 = true := by decide +kernel
private theorem five22520 : run (JointEval.check .five) 22520 4 = true := by decide +kernel
private theorem five22524 : run (JointEval.check .five) 22524 4 = true := by decide +kernel
theorem five : Span (JointEval.check .five) 22400 22528 := (join (join (join (join (join (sound five22400) (sound five22404)) (join (sound five22408) (sound five22412))) (join (join (sound five22416) (sound five22420)) (join (sound five22424) (sound five22428)))) (join (join (join (sound five22432) (sound five22436)) (join (sound five22440) (sound five22444))) (join (join (sound five22448) (sound five22452)) (join (sound five22456) (sound five22460))))) (join (join (join (join (sound five22464) (sound five22468)) (join (sound five22472) (sound five22476))) (join (join (sound five22480) (sound five22484)) (join (sound five22488) (sound five22492)))) (join (join (join (sound five22496) (sound five22500)) (join (sound five22504) (sound five22508))) (join (join (sound five22512) (sound five22516)) (join (sound five22520) (sound five22524))))))
end TuranK4Minus.JointShapeChecks7.B175
