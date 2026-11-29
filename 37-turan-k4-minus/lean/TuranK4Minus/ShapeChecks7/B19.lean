import TuranK4Minus.FastFive
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B19
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five1824 : run (FastFive.check .five) 1824 4 = true := by decide +kernel
private theorem five1828 : run (FastFive.check .five) 1828 4 = true := by decide +kernel
private theorem five1832 : run (FastFive.check .five) 1832 4 = true := by decide +kernel
private theorem five1836 : run (FastFive.check .five) 1836 4 = true := by decide +kernel
private theorem five1840 : run (FastFive.check .five) 1840 4 = true := by decide +kernel
private theorem five1844 : run (FastFive.check .five) 1844 4 = true := by decide +kernel
private theorem five1848 : run (FastFive.check .five) 1848 4 = true := by decide +kernel
private theorem five1852 : run (FastFive.check .five) 1852 4 = true := by decide +kernel
private theorem five1856 : run (FastFive.check .five) 1856 4 = true := by decide +kernel
private theorem five1860 : run (FastFive.check .five) 1860 4 = true := by decide +kernel
private theorem five1864 : run (FastFive.check .five) 1864 4 = true := by decide +kernel
private theorem five1868 : run (FastFive.check .five) 1868 4 = true := by decide +kernel
private theorem five1872 : run (FastFive.check .five) 1872 4 = true := by decide +kernel
private theorem five1876 : run (FastFive.check .five) 1876 4 = true := by decide +kernel
private theorem five1880 : run (FastFive.check .five) 1880 4 = true := by decide +kernel
private theorem five1884 : run (FastFive.check .five) 1884 4 = true := by decide +kernel
private theorem five1888 : run (FastFive.check .five) 1888 4 = true := by decide +kernel
private theorem five1892 : run (FastFive.check .five) 1892 4 = true := by decide +kernel
private theorem five1896 : run (FastFive.check .five) 1896 4 = true := by decide +kernel
private theorem five1900 : run (FastFive.check .five) 1900 4 = true := by decide +kernel
private theorem five1904 : run (FastFive.check .five) 1904 4 = true := by decide +kernel
private theorem five1908 : run (FastFive.check .five) 1908 4 = true := by decide +kernel
private theorem five1912 : run (FastFive.check .five) 1912 4 = true := by decide +kernel
private theorem five1916 : run (FastFive.check .five) 1916 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 1824 1920 := by
  intro i lo hi
  rw [← FastFive.check_eq]
  exact ((join (join (join (join (sound five1824) (join (sound five1828) (sound five1832))) (join (sound five1836) (join (sound five1840) (sound five1844)))) (join (join (sound five1848) (join (sound five1852) (sound five1856))) (join (sound five1860) (join (sound five1864) (sound five1868))))) (join (join (join (sound five1872) (join (sound five1876) (sound five1880))) (join (sound five1884) (join (sound five1888) (sound five1892)))) (join (join (sound five1896) (join (sound five1900) (sound five1904))) (join (sound five1908) (join (sound five1912) (sound five1916)))))) : Span (FastFive.check .five) 1824 1920) i lo hi
end TuranK4Minus.ShapeChecks7.B19
