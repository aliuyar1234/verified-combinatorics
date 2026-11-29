import TuranK4Minus.FastFive
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B18
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five1728 : run (FastFive.check .five) 1728 4 = true := by decide +kernel
private theorem five1732 : run (FastFive.check .five) 1732 4 = true := by decide +kernel
private theorem five1736 : run (FastFive.check .five) 1736 4 = true := by decide +kernel
private theorem five1740 : run (FastFive.check .five) 1740 4 = true := by decide +kernel
private theorem five1744 : run (FastFive.check .five) 1744 4 = true := by decide +kernel
private theorem five1748 : run (FastFive.check .five) 1748 4 = true := by decide +kernel
private theorem five1752 : run (FastFive.check .five) 1752 4 = true := by decide +kernel
private theorem five1756 : run (FastFive.check .five) 1756 4 = true := by decide +kernel
private theorem five1760 : run (FastFive.check .five) 1760 4 = true := by decide +kernel
private theorem five1764 : run (FastFive.check .five) 1764 4 = true := by decide +kernel
private theorem five1768 : run (FastFive.check .five) 1768 4 = true := by decide +kernel
private theorem five1772 : run (FastFive.check .five) 1772 4 = true := by decide +kernel
private theorem five1776 : run (FastFive.check .five) 1776 4 = true := by decide +kernel
private theorem five1780 : run (FastFive.check .five) 1780 4 = true := by decide +kernel
private theorem five1784 : run (FastFive.check .five) 1784 4 = true := by decide +kernel
private theorem five1788 : run (FastFive.check .five) 1788 4 = true := by decide +kernel
private theorem five1792 : run (FastFive.check .five) 1792 4 = true := by decide +kernel
private theorem five1796 : run (FastFive.check .five) 1796 4 = true := by decide +kernel
private theorem five1800 : run (FastFive.check .five) 1800 4 = true := by decide +kernel
private theorem five1804 : run (FastFive.check .five) 1804 4 = true := by decide +kernel
private theorem five1808 : run (FastFive.check .five) 1808 4 = true := by decide +kernel
private theorem five1812 : run (FastFive.check .five) 1812 4 = true := by decide +kernel
private theorem five1816 : run (FastFive.check .five) 1816 4 = true := by decide +kernel
private theorem five1820 : run (FastFive.check .five) 1820 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 1728 1824 := by
  intro i lo hi
  rw [← FastFive.check_eq]
  exact ((join (join (join (join (sound five1728) (join (sound five1732) (sound five1736))) (join (sound five1740) (join (sound five1744) (sound five1748)))) (join (join (sound five1752) (join (sound five1756) (sound five1760))) (join (sound five1764) (join (sound five1768) (sound five1772))))) (join (join (join (sound five1776) (join (sound five1780) (sound five1784))) (join (sound five1788) (join (sound five1792) (sound five1796)))) (join (join (sound five1800) (join (sound five1804) (sound five1808))) (join (sound five1812) (join (sound five1816) (sound five1820)))))) : Span (FastFive.check .five) 1728 1824) i lo hi
end TuranK4Minus.ShapeChecks7.B18
