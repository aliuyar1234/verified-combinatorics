import TuranK4Minus.FastFive
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B21
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five2016 : run (FastFive.check .five) 2016 4 = true := by decide +kernel
private theorem five2020 : run (FastFive.check .five) 2020 4 = true := by decide +kernel
private theorem five2024 : run (FastFive.check .five) 2024 4 = true := by decide +kernel
private theorem five2028 : run (FastFive.check .five) 2028 4 = true := by decide +kernel
private theorem five2032 : run (FastFive.check .five) 2032 4 = true := by decide +kernel
private theorem five2036 : run (FastFive.check .five) 2036 4 = true := by decide +kernel
private theorem five2040 : run (FastFive.check .five) 2040 4 = true := by decide +kernel
private theorem five2044 : run (FastFive.check .five) 2044 4 = true := by decide +kernel
private theorem five2048 : run (FastFive.check .five) 2048 4 = true := by decide +kernel
private theorem five2052 : run (FastFive.check .five) 2052 4 = true := by decide +kernel
private theorem five2056 : run (FastFive.check .five) 2056 4 = true := by decide +kernel
private theorem five2060 : run (FastFive.check .five) 2060 4 = true := by decide +kernel
private theorem five2064 : run (FastFive.check .five) 2064 4 = true := by decide +kernel
private theorem five2068 : run (FastFive.check .five) 2068 4 = true := by decide +kernel
private theorem five2072 : run (FastFive.check .five) 2072 4 = true := by decide +kernel
private theorem five2076 : run (FastFive.check .five) 2076 4 = true := by decide +kernel
private theorem five2080 : run (FastFive.check .five) 2080 4 = true := by decide +kernel
private theorem five2084 : run (FastFive.check .five) 2084 4 = true := by decide +kernel
private theorem five2088 : run (FastFive.check .five) 2088 4 = true := by decide +kernel
private theorem five2092 : run (FastFive.check .five) 2092 4 = true := by decide +kernel
private theorem five2096 : run (FastFive.check .five) 2096 4 = true := by decide +kernel
private theorem five2100 : run (FastFive.check .five) 2100 4 = true := by decide +kernel
private theorem five2104 : run (FastFive.check .five) 2104 4 = true := by decide +kernel
private theorem five2108 : run (FastFive.check .five) 2108 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 2016 2112 := by
  intro i lo hi
  rw [← FastFive.check_eq]
  exact ((join (join (join (join (sound five2016) (join (sound five2020) (sound five2024))) (join (sound five2028) (join (sound five2032) (sound five2036)))) (join (join (sound five2040) (join (sound five2044) (sound five2048))) (join (sound five2052) (join (sound five2056) (sound five2060))))) (join (join (join (sound five2064) (join (sound five2068) (sound five2072))) (join (sound five2076) (join (sound five2080) (sound five2084)))) (join (join (sound five2088) (join (sound five2092) (sound five2096))) (join (sound five2100) (join (sound five2104) (sound five2108)))))) : Span (FastFive.check .five) 2016 2112) i lo hi
end TuranK4Minus.ShapeChecks7.B21
