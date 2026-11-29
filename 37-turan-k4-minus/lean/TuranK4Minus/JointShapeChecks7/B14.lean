import TuranK4Minus.JointEval
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.JointShapeChecks7.B14
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five1792 : run (JointEval.check .five) 1792 4 = true := by decide +kernel
private theorem five1796 : run (JointEval.check .five) 1796 4 = true := by decide +kernel
private theorem five1800 : run (JointEval.check .five) 1800 4 = true := by decide +kernel
private theorem five1804 : run (JointEval.check .five) 1804 4 = true := by decide +kernel
private theorem five1808 : run (JointEval.check .five) 1808 4 = true := by decide +kernel
private theorem five1812 : run (JointEval.check .five) 1812 4 = true := by decide +kernel
private theorem five1816 : run (JointEval.check .five) 1816 4 = true := by decide +kernel
private theorem five1820 : run (JointEval.check .five) 1820 4 = true := by decide +kernel
private theorem five1824 : run (JointEval.check .five) 1824 4 = true := by decide +kernel
private theorem five1828 : run (JointEval.check .five) 1828 4 = true := by decide +kernel
private theorem five1832 : run (JointEval.check .five) 1832 4 = true := by decide +kernel
private theorem five1836 : run (JointEval.check .five) 1836 4 = true := by decide +kernel
private theorem five1840 : run (JointEval.check .five) 1840 4 = true := by decide +kernel
private theorem five1844 : run (JointEval.check .five) 1844 4 = true := by decide +kernel
private theorem five1848 : run (JointEval.check .five) 1848 4 = true := by decide +kernel
private theorem five1852 : run (JointEval.check .five) 1852 4 = true := by decide +kernel
private theorem five1856 : run (JointEval.check .five) 1856 4 = true := by decide +kernel
private theorem five1860 : run (JointEval.check .five) 1860 4 = true := by decide +kernel
private theorem five1864 : run (JointEval.check .five) 1864 4 = true := by decide +kernel
private theorem five1868 : run (JointEval.check .five) 1868 4 = true := by decide +kernel
private theorem five1872 : run (JointEval.check .five) 1872 4 = true := by decide +kernel
private theorem five1876 : run (JointEval.check .five) 1876 4 = true := by decide +kernel
private theorem five1880 : run (JointEval.check .five) 1880 4 = true := by decide +kernel
private theorem five1884 : run (JointEval.check .five) 1884 4 = true := by decide +kernel
private theorem five1888 : run (JointEval.check .five) 1888 4 = true := by decide +kernel
private theorem five1892 : run (JointEval.check .five) 1892 4 = true := by decide +kernel
private theorem five1896 : run (JointEval.check .five) 1896 4 = true := by decide +kernel
private theorem five1900 : run (JointEval.check .five) 1900 4 = true := by decide +kernel
private theorem five1904 : run (JointEval.check .five) 1904 4 = true := by decide +kernel
private theorem five1908 : run (JointEval.check .five) 1908 4 = true := by decide +kernel
private theorem five1912 : run (JointEval.check .five) 1912 4 = true := by decide +kernel
private theorem five1916 : run (JointEval.check .five) 1916 4 = true := by decide +kernel
theorem five : Span (JointEval.check .five) 1792 1920 := (join (join (join (join (join (sound five1792) (sound five1796)) (join (sound five1800) (sound five1804))) (join (join (sound five1808) (sound five1812)) (join (sound five1816) (sound five1820)))) (join (join (join (sound five1824) (sound five1828)) (join (sound five1832) (sound five1836))) (join (join (sound five1840) (sound five1844)) (join (sound five1848) (sound five1852))))) (join (join (join (join (sound five1856) (sound five1860)) (join (sound five1864) (sound five1868))) (join (join (sound five1872) (sound five1876)) (join (sound five1880) (sound five1884)))) (join (join (join (sound five1888) (sound five1892)) (join (sound five1896) (sound five1900))) (join (join (sound five1904) (sound five1908)) (join (sound five1912) (sound five1916))))))
end TuranK4Minus.JointShapeChecks7.B14
