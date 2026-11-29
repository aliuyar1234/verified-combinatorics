import TuranK4Minus.FastFive
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B23
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five2208 : run (FastFive.check .five) 2208 4 = true := by decide +kernel
private theorem five2212 : run (FastFive.check .five) 2212 4 = true := by decide +kernel
private theorem five2216 : run (FastFive.check .five) 2216 4 = true := by decide +kernel
private theorem five2220 : run (FastFive.check .five) 2220 4 = true := by decide +kernel
private theorem five2224 : run (FastFive.check .five) 2224 4 = true := by decide +kernel
private theorem five2228 : run (FastFive.check .five) 2228 4 = true := by decide +kernel
private theorem five2232 : run (FastFive.check .five) 2232 4 = true := by decide +kernel
private theorem five2236 : run (FastFive.check .five) 2236 4 = true := by decide +kernel
private theorem five2240 : run (FastFive.check .five) 2240 4 = true := by decide +kernel
private theorem five2244 : run (FastFive.check .five) 2244 4 = true := by decide +kernel
private theorem five2248 : run (FastFive.check .five) 2248 4 = true := by decide +kernel
private theorem five2252 : run (FastFive.check .five) 2252 4 = true := by decide +kernel
private theorem five2256 : run (FastFive.check .five) 2256 4 = true := by decide +kernel
private theorem five2260 : run (FastFive.check .five) 2260 4 = true := by decide +kernel
private theorem five2264 : run (FastFive.check .five) 2264 4 = true := by decide +kernel
private theorem five2268 : run (FastFive.check .five) 2268 4 = true := by decide +kernel
private theorem five2272 : run (FastFive.check .five) 2272 4 = true := by decide +kernel
private theorem five2276 : run (FastFive.check .five) 2276 4 = true := by decide +kernel
private theorem five2280 : run (FastFive.check .five) 2280 4 = true := by decide +kernel
private theorem five2284 : run (FastFive.check .five) 2284 4 = true := by decide +kernel
private theorem five2288 : run (FastFive.check .five) 2288 4 = true := by decide +kernel
private theorem five2292 : run (FastFive.check .five) 2292 4 = true := by decide +kernel
private theorem five2296 : run (FastFive.check .five) 2296 4 = true := by decide +kernel
private theorem five2300 : run (FastFive.check .five) 2300 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 2208 2304 := by
  intro i lo hi
  rw [← FastFive.check_eq]
  exact ((join (join (join (join (sound five2208) (join (sound five2212) (sound five2216))) (join (sound five2220) (join (sound five2224) (sound five2228)))) (join (join (sound five2232) (join (sound five2236) (sound five2240))) (join (sound five2244) (join (sound five2248) (sound five2252))))) (join (join (join (sound five2256) (join (sound five2260) (sound five2264))) (join (sound five2268) (join (sound five2272) (sound five2276)))) (join (join (sound five2280) (join (sound five2284) (sound five2288))) (join (sound five2292) (join (sound five2296) (sound five2300)))))) : Span (FastFive.check .five) 2208 2304) i lo hi
end TuranK4Minus.ShapeChecks7.B23
