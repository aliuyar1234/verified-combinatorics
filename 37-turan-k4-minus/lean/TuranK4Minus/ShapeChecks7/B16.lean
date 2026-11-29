import TuranK4Minus.FastFive
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B16
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five1536 : run (FastFive.check .five) 1536 4 = true := by decide +kernel
private theorem five1540 : run (FastFive.check .five) 1540 4 = true := by decide +kernel
private theorem five1544 : run (FastFive.check .five) 1544 4 = true := by decide +kernel
private theorem five1548 : run (FastFive.check .five) 1548 4 = true := by decide +kernel
private theorem five1552 : run (FastFive.check .five) 1552 4 = true := by decide +kernel
private theorem five1556 : run (FastFive.check .five) 1556 4 = true := by decide +kernel
private theorem five1560 : run (FastFive.check .five) 1560 4 = true := by decide +kernel
private theorem five1564 : run (FastFive.check .five) 1564 4 = true := by decide +kernel
private theorem five1568 : run (FastFive.check .five) 1568 4 = true := by decide +kernel
private theorem five1572 : run (FastFive.check .five) 1572 4 = true := by decide +kernel
private theorem five1576 : run (FastFive.check .five) 1576 4 = true := by decide +kernel
private theorem five1580 : run (FastFive.check .five) 1580 4 = true := by decide +kernel
private theorem five1584 : run (FastFive.check .five) 1584 4 = true := by decide +kernel
private theorem five1588 : run (FastFive.check .five) 1588 4 = true := by decide +kernel
private theorem five1592 : run (FastFive.check .five) 1592 4 = true := by decide +kernel
private theorem five1596 : run (FastFive.check .five) 1596 4 = true := by decide +kernel
private theorem five1600 : run (FastFive.check .five) 1600 4 = true := by decide +kernel
private theorem five1604 : run (FastFive.check .five) 1604 4 = true := by decide +kernel
private theorem five1608 : run (FastFive.check .five) 1608 4 = true := by decide +kernel
private theorem five1612 : run (FastFive.check .five) 1612 4 = true := by decide +kernel
private theorem five1616 : run (FastFive.check .five) 1616 4 = true := by decide +kernel
private theorem five1620 : run (FastFive.check .five) 1620 4 = true := by decide +kernel
private theorem five1624 : run (FastFive.check .five) 1624 4 = true := by decide +kernel
private theorem five1628 : run (FastFive.check .five) 1628 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 1536 1632 := by
  intro i lo hi
  rw [← FastFive.check_eq]
  exact ((join (join (join (join (sound five1536) (join (sound five1540) (sound five1544))) (join (sound five1548) (join (sound five1552) (sound five1556)))) (join (join (sound five1560) (join (sound five1564) (sound five1568))) (join (sound five1572) (join (sound five1576) (sound five1580))))) (join (join (join (sound five1584) (join (sound five1588) (sound five1592))) (join (sound five1596) (join (sound five1600) (sound five1604)))) (join (join (sound five1608) (join (sound five1612) (sound five1616))) (join (sound five1620) (join (sound five1624) (sound five1628)))))) : Span (FastFive.check .five) 1536 1632) i lo hi
end TuranK4Minus.ShapeChecks7.B16
