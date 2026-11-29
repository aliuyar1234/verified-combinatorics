import TuranK4Minus.JointEval
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.JointShapeChecks7.B12
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five1536 : run (JointEval.check .five) 1536 4 = true := by decide +kernel
private theorem five1540 : run (JointEval.check .five) 1540 4 = true := by decide +kernel
private theorem five1544 : run (JointEval.check .five) 1544 4 = true := by decide +kernel
private theorem five1548 : run (JointEval.check .five) 1548 4 = true := by decide +kernel
private theorem five1552 : run (JointEval.check .five) 1552 4 = true := by decide +kernel
private theorem five1556 : run (JointEval.check .five) 1556 4 = true := by decide +kernel
private theorem five1560 : run (JointEval.check .five) 1560 4 = true := by decide +kernel
private theorem five1564 : run (JointEval.check .five) 1564 4 = true := by decide +kernel
private theorem five1568 : run (JointEval.check .five) 1568 4 = true := by decide +kernel
private theorem five1572 : run (JointEval.check .five) 1572 4 = true := by decide +kernel
private theorem five1576 : run (JointEval.check .five) 1576 4 = true := by decide +kernel
private theorem five1580 : run (JointEval.check .five) 1580 4 = true := by decide +kernel
private theorem five1584 : run (JointEval.check .five) 1584 4 = true := by decide +kernel
private theorem five1588 : run (JointEval.check .five) 1588 4 = true := by decide +kernel
private theorem five1592 : run (JointEval.check .five) 1592 4 = true := by decide +kernel
private theorem five1596 : run (JointEval.check .five) 1596 4 = true := by decide +kernel
private theorem five1600 : run (JointEval.check .five) 1600 4 = true := by decide +kernel
private theorem five1604 : run (JointEval.check .five) 1604 4 = true := by decide +kernel
private theorem five1608 : run (JointEval.check .five) 1608 4 = true := by decide +kernel
private theorem five1612 : run (JointEval.check .five) 1612 4 = true := by decide +kernel
private theorem five1616 : run (JointEval.check .five) 1616 4 = true := by decide +kernel
private theorem five1620 : run (JointEval.check .five) 1620 4 = true := by decide +kernel
private theorem five1624 : run (JointEval.check .five) 1624 4 = true := by decide +kernel
private theorem five1628 : run (JointEval.check .five) 1628 4 = true := by decide +kernel
private theorem five1632 : run (JointEval.check .five) 1632 4 = true := by decide +kernel
private theorem five1636 : run (JointEval.check .five) 1636 4 = true := by decide +kernel
private theorem five1640 : run (JointEval.check .five) 1640 4 = true := by decide +kernel
private theorem five1644 : run (JointEval.check .five) 1644 4 = true := by decide +kernel
private theorem five1648 : run (JointEval.check .five) 1648 4 = true := by decide +kernel
private theorem five1652 : run (JointEval.check .five) 1652 4 = true := by decide +kernel
private theorem five1656 : run (JointEval.check .five) 1656 4 = true := by decide +kernel
private theorem five1660 : run (JointEval.check .five) 1660 4 = true := by decide +kernel
theorem five : Span (JointEval.check .five) 1536 1664 := (join (join (join (join (join (sound five1536) (sound five1540)) (join (sound five1544) (sound five1548))) (join (join (sound five1552) (sound five1556)) (join (sound five1560) (sound five1564)))) (join (join (join (sound five1568) (sound five1572)) (join (sound five1576) (sound five1580))) (join (join (sound five1584) (sound five1588)) (join (sound five1592) (sound five1596))))) (join (join (join (join (sound five1600) (sound five1604)) (join (sound five1608) (sound five1612))) (join (join (sound five1616) (sound five1620)) (join (sound five1624) (sound five1628)))) (join (join (join (sound five1632) (sound five1636)) (join (sound five1640) (sound five1644))) (join (join (sound five1648) (sound five1652)) (join (sound five1656) (sound five1660))))))
end TuranK4Minus.JointShapeChecks7.B12
