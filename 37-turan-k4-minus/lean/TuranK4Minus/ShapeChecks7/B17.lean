import TuranK4Minus.FastFive
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B17
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five1632 : run (FastFive.check .five) 1632 4 = true := by decide +kernel
private theorem five1636 : run (FastFive.check .five) 1636 4 = true := by decide +kernel
private theorem five1640 : run (FastFive.check .five) 1640 4 = true := by decide +kernel
private theorem five1644 : run (FastFive.check .five) 1644 4 = true := by decide +kernel
private theorem five1648 : run (FastFive.check .five) 1648 4 = true := by decide +kernel
private theorem five1652 : run (FastFive.check .five) 1652 4 = true := by decide +kernel
private theorem five1656 : run (FastFive.check .five) 1656 4 = true := by decide +kernel
private theorem five1660 : run (FastFive.check .five) 1660 4 = true := by decide +kernel
private theorem five1664 : run (FastFive.check .five) 1664 4 = true := by decide +kernel
private theorem five1668 : run (FastFive.check .five) 1668 4 = true := by decide +kernel
private theorem five1672 : run (FastFive.check .five) 1672 4 = true := by decide +kernel
private theorem five1676 : run (FastFive.check .five) 1676 4 = true := by decide +kernel
private theorem five1680 : run (FastFive.check .five) 1680 4 = true := by decide +kernel
private theorem five1684 : run (FastFive.check .five) 1684 4 = true := by decide +kernel
private theorem five1688 : run (FastFive.check .five) 1688 4 = true := by decide +kernel
private theorem five1692 : run (FastFive.check .five) 1692 4 = true := by decide +kernel
private theorem five1696 : run (FastFive.check .five) 1696 4 = true := by decide +kernel
private theorem five1700 : run (FastFive.check .five) 1700 4 = true := by decide +kernel
private theorem five1704 : run (FastFive.check .five) 1704 4 = true := by decide +kernel
private theorem five1708 : run (FastFive.check .five) 1708 4 = true := by decide +kernel
private theorem five1712 : run (FastFive.check .five) 1712 4 = true := by decide +kernel
private theorem five1716 : run (FastFive.check .five) 1716 4 = true := by decide +kernel
private theorem five1720 : run (FastFive.check .five) 1720 4 = true := by decide +kernel
private theorem five1724 : run (FastFive.check .five) 1724 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 1632 1728 := by
  intro i lo hi
  rw [← FastFive.check_eq]
  exact ((join (join (join (join (sound five1632) (join (sound five1636) (sound five1640))) (join (sound five1644) (join (sound five1648) (sound five1652)))) (join (join (sound five1656) (join (sound five1660) (sound five1664))) (join (sound five1668) (join (sound five1672) (sound five1676))))) (join (join (join (sound five1680) (join (sound five1684) (sound five1688))) (join (sound five1692) (join (sound five1696) (sound five1700)))) (join (join (sound five1704) (join (sound five1708) (sound five1712))) (join (sound five1716) (join (sound five1720) (sound five1724)))))) : Span (FastFive.check .five) 1632 1728) i lo hi
end TuranK4Minus.ShapeChecks7.B17
