import TuranK4Minus.FastFive
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B15
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five1440 : run (FastFive.check .five) 1440 4 = true := by decide +kernel
private theorem five1444 : run (FastFive.check .five) 1444 4 = true := by decide +kernel
private theorem five1448 : run (FastFive.check .five) 1448 4 = true := by decide +kernel
private theorem five1452 : run (FastFive.check .five) 1452 4 = true := by decide +kernel
private theorem five1456 : run (FastFive.check .five) 1456 4 = true := by decide +kernel
private theorem five1460 : run (FastFive.check .five) 1460 4 = true := by decide +kernel
private theorem five1464 : run (FastFive.check .five) 1464 4 = true := by decide +kernel
private theorem five1468 : run (FastFive.check .five) 1468 4 = true := by decide +kernel
private theorem five1472 : run (FastFive.check .five) 1472 4 = true := by decide +kernel
private theorem five1476 : run (FastFive.check .five) 1476 4 = true := by decide +kernel
private theorem five1480 : run (FastFive.check .five) 1480 4 = true := by decide +kernel
private theorem five1484 : run (FastFive.check .five) 1484 4 = true := by decide +kernel
private theorem five1488 : run (FastFive.check .five) 1488 4 = true := by decide +kernel
private theorem five1492 : run (FastFive.check .five) 1492 4 = true := by decide +kernel
private theorem five1496 : run (FastFive.check .five) 1496 4 = true := by decide +kernel
private theorem five1500 : run (FastFive.check .five) 1500 4 = true := by decide +kernel
private theorem five1504 : run (FastFive.check .five) 1504 4 = true := by decide +kernel
private theorem five1508 : run (FastFive.check .five) 1508 4 = true := by decide +kernel
private theorem five1512 : run (FastFive.check .five) 1512 4 = true := by decide +kernel
private theorem five1516 : run (FastFive.check .five) 1516 4 = true := by decide +kernel
private theorem five1520 : run (FastFive.check .five) 1520 4 = true := by decide +kernel
private theorem five1524 : run (FastFive.check .five) 1524 4 = true := by decide +kernel
private theorem five1528 : run (FastFive.check .five) 1528 4 = true := by decide +kernel
private theorem five1532 : run (FastFive.check .five) 1532 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 1440 1536 := by
  intro i lo hi
  rw [← FastFive.check_eq]
  exact ((join (join (join (join (sound five1440) (join (sound five1444) (sound five1448))) (join (sound five1452) (join (sound five1456) (sound five1460)))) (join (join (sound five1464) (join (sound five1468) (sound five1472))) (join (sound five1476) (join (sound five1480) (sound five1484))))) (join (join (join (sound five1488) (join (sound five1492) (sound five1496))) (join (sound five1500) (join (sound five1504) (sound five1508)))) (join (join (sound five1512) (join (sound five1516) (sound five1520))) (join (sound five1524) (join (sound five1528) (sound five1532)))))) : Span (FastFive.check .five) 1440 1536) i lo hi
end TuranK4Minus.ShapeChecks7.B15
