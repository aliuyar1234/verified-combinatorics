import TuranK4Minus.JointEval
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.JointShapeChecks7.B13
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five1664 : run (JointEval.check .five) 1664 4 = true := by decide +kernel
private theorem five1668 : run (JointEval.check .five) 1668 4 = true := by decide +kernel
private theorem five1672 : run (JointEval.check .five) 1672 4 = true := by decide +kernel
private theorem five1676 : run (JointEval.check .five) 1676 4 = true := by decide +kernel
private theorem five1680 : run (JointEval.check .five) 1680 4 = true := by decide +kernel
private theorem five1684 : run (JointEval.check .five) 1684 4 = true := by decide +kernel
private theorem five1688 : run (JointEval.check .five) 1688 4 = true := by decide +kernel
private theorem five1692 : run (JointEval.check .five) 1692 4 = true := by decide +kernel
private theorem five1696 : run (JointEval.check .five) 1696 4 = true := by decide +kernel
private theorem five1700 : run (JointEval.check .five) 1700 4 = true := by decide +kernel
private theorem five1704 : run (JointEval.check .five) 1704 4 = true := by decide +kernel
private theorem five1708 : run (JointEval.check .five) 1708 4 = true := by decide +kernel
private theorem five1712 : run (JointEval.check .five) 1712 4 = true := by decide +kernel
private theorem five1716 : run (JointEval.check .five) 1716 4 = true := by decide +kernel
private theorem five1720 : run (JointEval.check .five) 1720 4 = true := by decide +kernel
private theorem five1724 : run (JointEval.check .five) 1724 4 = true := by decide +kernel
private theorem five1728 : run (JointEval.check .five) 1728 4 = true := by decide +kernel
private theorem five1732 : run (JointEval.check .five) 1732 4 = true := by decide +kernel
private theorem five1736 : run (JointEval.check .five) 1736 4 = true := by decide +kernel
private theorem five1740 : run (JointEval.check .five) 1740 4 = true := by decide +kernel
private theorem five1744 : run (JointEval.check .five) 1744 4 = true := by decide +kernel
private theorem five1748 : run (JointEval.check .five) 1748 4 = true := by decide +kernel
private theorem five1752 : run (JointEval.check .five) 1752 4 = true := by decide +kernel
private theorem five1756 : run (JointEval.check .five) 1756 4 = true := by decide +kernel
private theorem five1760 : run (JointEval.check .five) 1760 4 = true := by decide +kernel
private theorem five1764 : run (JointEval.check .five) 1764 4 = true := by decide +kernel
private theorem five1768 : run (JointEval.check .five) 1768 4 = true := by decide +kernel
private theorem five1772 : run (JointEval.check .five) 1772 4 = true := by decide +kernel
private theorem five1776 : run (JointEval.check .five) 1776 4 = true := by decide +kernel
private theorem five1780 : run (JointEval.check .five) 1780 4 = true := by decide +kernel
private theorem five1784 : run (JointEval.check .five) 1784 4 = true := by decide +kernel
private theorem five1788 : run (JointEval.check .five) 1788 4 = true := by decide +kernel
theorem five : Span (JointEval.check .five) 1664 1792 := (join (join (join (join (join (sound five1664) (sound five1668)) (join (sound five1672) (sound five1676))) (join (join (sound five1680) (sound five1684)) (join (sound five1688) (sound five1692)))) (join (join (join (sound five1696) (sound five1700)) (join (sound five1704) (sound five1708))) (join (join (sound five1712) (sound five1716)) (join (sound five1720) (sound five1724))))) (join (join (join (join (sound five1728) (sound five1732)) (join (sound five1736) (sound five1740))) (join (join (sound five1744) (sound five1748)) (join (sound five1752) (sound five1756)))) (join (join (join (sound five1760) (sound five1764)) (join (sound five1768) (sound five1772))) (join (join (sound five1776) (sound five1780)) (join (sound five1784) (sound five1788))))))
end TuranK4Minus.JointShapeChecks7.B13
