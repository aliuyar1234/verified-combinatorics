import TuranK4Minus.JointEval
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.JointShapeChecks7.B50
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five6400 : run (JointEval.check .five) 6400 4 = true := by decide +kernel
private theorem five6404 : run (JointEval.check .five) 6404 4 = true := by decide +kernel
private theorem five6408 : run (JointEval.check .five) 6408 4 = true := by decide +kernel
private theorem five6412 : run (JointEval.check .five) 6412 4 = true := by decide +kernel
private theorem five6416 : run (JointEval.check .five) 6416 4 = true := by decide +kernel
private theorem five6420 : run (JointEval.check .five) 6420 4 = true := by decide +kernel
private theorem five6424 : run (JointEval.check .five) 6424 4 = true := by decide +kernel
private theorem five6428 : run (JointEval.check .five) 6428 4 = true := by decide +kernel
private theorem five6432 : run (JointEval.check .five) 6432 4 = true := by decide +kernel
private theorem five6436 : run (JointEval.check .five) 6436 4 = true := by decide +kernel
private theorem five6440 : run (JointEval.check .five) 6440 4 = true := by decide +kernel
private theorem five6444 : run (JointEval.check .five) 6444 4 = true := by decide +kernel
private theorem five6448 : run (JointEval.check .five) 6448 4 = true := by decide +kernel
private theorem five6452 : run (JointEval.check .five) 6452 4 = true := by decide +kernel
private theorem five6456 : run (JointEval.check .five) 6456 4 = true := by decide +kernel
private theorem five6460 : run (JointEval.check .five) 6460 4 = true := by decide +kernel
private theorem five6464 : run (JointEval.check .five) 6464 4 = true := by decide +kernel
private theorem five6468 : run (JointEval.check .five) 6468 4 = true := by decide +kernel
private theorem five6472 : run (JointEval.check .five) 6472 4 = true := by decide +kernel
private theorem five6476 : run (JointEval.check .five) 6476 4 = true := by decide +kernel
private theorem five6480 : run (JointEval.check .five) 6480 4 = true := by decide +kernel
private theorem five6484 : run (JointEval.check .five) 6484 4 = true := by decide +kernel
private theorem five6488 : run (JointEval.check .five) 6488 4 = true := by decide +kernel
private theorem five6492 : run (JointEval.check .five) 6492 4 = true := by decide +kernel
private theorem five6496 : run (JointEval.check .five) 6496 4 = true := by decide +kernel
private theorem five6500 : run (JointEval.check .five) 6500 4 = true := by decide +kernel
private theorem five6504 : run (JointEval.check .five) 6504 4 = true := by decide +kernel
private theorem five6508 : run (JointEval.check .five) 6508 4 = true := by decide +kernel
private theorem five6512 : run (JointEval.check .five) 6512 4 = true := by decide +kernel
private theorem five6516 : run (JointEval.check .five) 6516 4 = true := by decide +kernel
private theorem five6520 : run (JointEval.check .five) 6520 4 = true := by decide +kernel
private theorem five6524 : run (JointEval.check .five) 6524 4 = true := by decide +kernel
theorem five : Span (JointEval.check .five) 6400 6528 := (join (join (join (join (join (sound five6400) (sound five6404)) (join (sound five6408) (sound five6412))) (join (join (sound five6416) (sound five6420)) (join (sound five6424) (sound five6428)))) (join (join (join (sound five6432) (sound five6436)) (join (sound five6440) (sound five6444))) (join (join (sound five6448) (sound five6452)) (join (sound five6456) (sound five6460))))) (join (join (join (join (sound five6464) (sound five6468)) (join (sound five6472) (sound five6476))) (join (join (sound five6480) (sound five6484)) (join (sound five6488) (sound five6492)))) (join (join (join (sound five6496) (sound five6500)) (join (sound five6504) (sound five6508))) (join (join (sound five6512) (sound five6516)) (join (sound five6520) (sound five6524))))))
end TuranK4Minus.JointShapeChecks7.B50
