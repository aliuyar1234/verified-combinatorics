import TuranK4Minus.FastFive
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B22
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five2112 : run (FastFive.check .five) 2112 4 = true := by decide +kernel
private theorem five2116 : run (FastFive.check .five) 2116 4 = true := by decide +kernel
private theorem five2120 : run (FastFive.check .five) 2120 4 = true := by decide +kernel
private theorem five2124 : run (FastFive.check .five) 2124 4 = true := by decide +kernel
private theorem five2128 : run (FastFive.check .five) 2128 4 = true := by decide +kernel
private theorem five2132 : run (FastFive.check .five) 2132 4 = true := by decide +kernel
private theorem five2136 : run (FastFive.check .five) 2136 4 = true := by decide +kernel
private theorem five2140 : run (FastFive.check .five) 2140 4 = true := by decide +kernel
private theorem five2144 : run (FastFive.check .five) 2144 4 = true := by decide +kernel
private theorem five2148 : run (FastFive.check .five) 2148 4 = true := by decide +kernel
private theorem five2152 : run (FastFive.check .five) 2152 4 = true := by decide +kernel
private theorem five2156 : run (FastFive.check .five) 2156 4 = true := by decide +kernel
private theorem five2160 : run (FastFive.check .five) 2160 4 = true := by decide +kernel
private theorem five2164 : run (FastFive.check .five) 2164 4 = true := by decide +kernel
private theorem five2168 : run (FastFive.check .five) 2168 4 = true := by decide +kernel
private theorem five2172 : run (FastFive.check .five) 2172 4 = true := by decide +kernel
private theorem five2176 : run (FastFive.check .five) 2176 4 = true := by decide +kernel
private theorem five2180 : run (FastFive.check .five) 2180 4 = true := by decide +kernel
private theorem five2184 : run (FastFive.check .five) 2184 4 = true := by decide +kernel
private theorem five2188 : run (FastFive.check .five) 2188 4 = true := by decide +kernel
private theorem five2192 : run (FastFive.check .five) 2192 4 = true := by decide +kernel
private theorem five2196 : run (FastFive.check .five) 2196 4 = true := by decide +kernel
private theorem five2200 : run (FastFive.check .five) 2200 4 = true := by decide +kernel
private theorem five2204 : run (FastFive.check .five) 2204 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 2112 2208 := by
  intro i lo hi
  rw [← FastFive.check_eq]
  exact ((join (join (join (join (sound five2112) (join (sound five2116) (sound five2120))) (join (sound five2124) (join (sound five2128) (sound five2132)))) (join (join (sound five2136) (join (sound five2140) (sound five2144))) (join (sound five2148) (join (sound five2152) (sound five2156))))) (join (join (join (sound five2160) (join (sound five2164) (sound five2168))) (join (sound five2172) (join (sound five2176) (sound five2180)))) (join (join (sound five2184) (join (sound five2188) (sound five2192))) (join (sound five2196) (join (sound five2200) (sound five2204)))))) : Span (FastFive.check .five) 2112 2208) i lo hi
end TuranK4Minus.ShapeChecks7.B22
