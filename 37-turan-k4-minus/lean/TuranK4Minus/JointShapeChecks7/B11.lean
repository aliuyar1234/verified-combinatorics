import TuranK4Minus.JointEval
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.JointShapeChecks7.B11
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five1408 : run (JointEval.check .five) 1408 4 = true := by decide +kernel
private theorem five1412 : run (JointEval.check .five) 1412 4 = true := by decide +kernel
private theorem five1416 : run (JointEval.check .five) 1416 4 = true := by decide +kernel
private theorem five1420 : run (JointEval.check .five) 1420 4 = true := by decide +kernel
private theorem five1424 : run (JointEval.check .five) 1424 4 = true := by decide +kernel
private theorem five1428 : run (JointEval.check .five) 1428 4 = true := by decide +kernel
private theorem five1432 : run (JointEval.check .five) 1432 4 = true := by decide +kernel
private theorem five1436 : run (JointEval.check .five) 1436 4 = true := by decide +kernel
private theorem five1440 : run (JointEval.check .five) 1440 4 = true := by decide +kernel
private theorem five1444 : run (JointEval.check .five) 1444 4 = true := by decide +kernel
private theorem five1448 : run (JointEval.check .five) 1448 4 = true := by decide +kernel
private theorem five1452 : run (JointEval.check .five) 1452 4 = true := by decide +kernel
private theorem five1456 : run (JointEval.check .five) 1456 4 = true := by decide +kernel
private theorem five1460 : run (JointEval.check .five) 1460 4 = true := by decide +kernel
private theorem five1464 : run (JointEval.check .five) 1464 4 = true := by decide +kernel
private theorem five1468 : run (JointEval.check .five) 1468 4 = true := by decide +kernel
private theorem five1472 : run (JointEval.check .five) 1472 4 = true := by decide +kernel
private theorem five1476 : run (JointEval.check .five) 1476 4 = true := by decide +kernel
private theorem five1480 : run (JointEval.check .five) 1480 4 = true := by decide +kernel
private theorem five1484 : run (JointEval.check .five) 1484 4 = true := by decide +kernel
private theorem five1488 : run (JointEval.check .five) 1488 4 = true := by decide +kernel
private theorem five1492 : run (JointEval.check .five) 1492 4 = true := by decide +kernel
private theorem five1496 : run (JointEval.check .five) 1496 4 = true := by decide +kernel
private theorem five1500 : run (JointEval.check .five) 1500 4 = true := by decide +kernel
private theorem five1504 : run (JointEval.check .five) 1504 4 = true := by decide +kernel
private theorem five1508 : run (JointEval.check .five) 1508 4 = true := by decide +kernel
private theorem five1512 : run (JointEval.check .five) 1512 4 = true := by decide +kernel
private theorem five1516 : run (JointEval.check .five) 1516 4 = true := by decide +kernel
private theorem five1520 : run (JointEval.check .five) 1520 4 = true := by decide +kernel
private theorem five1524 : run (JointEval.check .five) 1524 4 = true := by decide +kernel
private theorem five1528 : run (JointEval.check .five) 1528 4 = true := by decide +kernel
private theorem five1532 : run (JointEval.check .five) 1532 4 = true := by decide +kernel
theorem five : Span (JointEval.check .five) 1408 1536 := (join (join (join (join (join (sound five1408) (sound five1412)) (join (sound five1416) (sound five1420))) (join (join (sound five1424) (sound five1428)) (join (sound five1432) (sound five1436)))) (join (join (join (sound five1440) (sound five1444)) (join (sound five1448) (sound five1452))) (join (join (sound five1456) (sound five1460)) (join (sound five1464) (sound five1468))))) (join (join (join (join (sound five1472) (sound five1476)) (join (sound five1480) (sound five1484))) (join (join (sound five1488) (sound five1492)) (join (sound five1496) (sound five1500)))) (join (join (join (sound five1504) (sound five1508)) (join (sound five1512) (sound five1516))) (join (join (sound five1520) (sound five1524)) (join (sound five1528) (sound five1532))))))
end TuranK4Minus.JointShapeChecks7.B11
