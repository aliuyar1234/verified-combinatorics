import TuranK4Minus.FastFive
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B20
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five1920 : run (FastFive.check .five) 1920 4 = true := by decide +kernel
private theorem five1924 : run (FastFive.check .five) 1924 4 = true := by decide +kernel
private theorem five1928 : run (FastFive.check .five) 1928 4 = true := by decide +kernel
private theorem five1932 : run (FastFive.check .five) 1932 4 = true := by decide +kernel
private theorem five1936 : run (FastFive.check .five) 1936 4 = true := by decide +kernel
private theorem five1940 : run (FastFive.check .five) 1940 4 = true := by decide +kernel
private theorem five1944 : run (FastFive.check .five) 1944 4 = true := by decide +kernel
private theorem five1948 : run (FastFive.check .five) 1948 4 = true := by decide +kernel
private theorem five1952 : run (FastFive.check .five) 1952 4 = true := by decide +kernel
private theorem five1956 : run (FastFive.check .five) 1956 4 = true := by decide +kernel
private theorem five1960 : run (FastFive.check .five) 1960 4 = true := by decide +kernel
private theorem five1964 : run (FastFive.check .five) 1964 4 = true := by decide +kernel
private theorem five1968 : run (FastFive.check .five) 1968 4 = true := by decide +kernel
private theorem five1972 : run (FastFive.check .five) 1972 4 = true := by decide +kernel
private theorem five1976 : run (FastFive.check .five) 1976 4 = true := by decide +kernel
private theorem five1980 : run (FastFive.check .five) 1980 4 = true := by decide +kernel
private theorem five1984 : run (FastFive.check .five) 1984 4 = true := by decide +kernel
private theorem five1988 : run (FastFive.check .five) 1988 4 = true := by decide +kernel
private theorem five1992 : run (FastFive.check .five) 1992 4 = true := by decide +kernel
private theorem five1996 : run (FastFive.check .five) 1996 4 = true := by decide +kernel
private theorem five2000 : run (FastFive.check .five) 2000 4 = true := by decide +kernel
private theorem five2004 : run (FastFive.check .five) 2004 4 = true := by decide +kernel
private theorem five2008 : run (FastFive.check .five) 2008 4 = true := by decide +kernel
private theorem five2012 : run (FastFive.check .five) 2012 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 1920 2016 := by
  intro i lo hi
  rw [← FastFive.check_eq]
  exact ((join (join (join (join (sound five1920) (join (sound five1924) (sound five1928))) (join (sound five1932) (join (sound five1936) (sound five1940)))) (join (join (sound five1944) (join (sound five1948) (sound five1952))) (join (sound five1956) (join (sound five1960) (sound five1964))))) (join (join (join (sound five1968) (join (sound five1972) (sound five1976))) (join (sound five1980) (join (sound five1984) (sound five1988)))) (join (join (sound five1992) (join (sound five1996) (sound five2000))) (join (sound five2004) (join (sound five2008) (sound five2012)))))) : Span (FastFive.check .five) 1920 2016) i lo hi
end TuranK4Minus.ShapeChecks7.B20
