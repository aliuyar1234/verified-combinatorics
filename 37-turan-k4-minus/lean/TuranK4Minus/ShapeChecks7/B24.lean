import TuranK4Minus.FastFive
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B24
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five2304 : run (FastFive.check .five) 2304 4 = true := by decide +kernel
private theorem five2308 : run (FastFive.check .five) 2308 4 = true := by decide +kernel
private theorem five2312 : run (FastFive.check .five) 2312 4 = true := by decide +kernel
private theorem five2316 : run (FastFive.check .five) 2316 4 = true := by decide +kernel
private theorem five2320 : run (FastFive.check .five) 2320 4 = true := by decide +kernel
private theorem five2324 : run (FastFive.check .five) 2324 4 = true := by decide +kernel
private theorem five2328 : run (FastFive.check .five) 2328 4 = true := by decide +kernel
private theorem five2332 : run (FastFive.check .five) 2332 4 = true := by decide +kernel
private theorem five2336 : run (FastFive.check .five) 2336 4 = true := by decide +kernel
private theorem five2340 : run (FastFive.check .five) 2340 4 = true := by decide +kernel
private theorem five2344 : run (FastFive.check .five) 2344 4 = true := by decide +kernel
private theorem five2348 : run (FastFive.check .five) 2348 4 = true := by decide +kernel
private theorem five2352 : run (FastFive.check .five) 2352 4 = true := by decide +kernel
private theorem five2356 : run (FastFive.check .five) 2356 4 = true := by decide +kernel
private theorem five2360 : run (FastFive.check .five) 2360 4 = true := by decide +kernel
private theorem five2364 : run (FastFive.check .five) 2364 4 = true := by decide +kernel
private theorem five2368 : run (FastFive.check .five) 2368 4 = true := by decide +kernel
private theorem five2372 : run (FastFive.check .five) 2372 4 = true := by decide +kernel
private theorem five2376 : run (FastFive.check .five) 2376 4 = true := by decide +kernel
private theorem five2380 : run (FastFive.check .five) 2380 4 = true := by decide +kernel
private theorem five2384 : run (FastFive.check .five) 2384 4 = true := by decide +kernel
private theorem five2388 : run (FastFive.check .five) 2388 4 = true := by decide +kernel
private theorem five2392 : run (FastFive.check .five) 2392 4 = true := by decide +kernel
private theorem five2396 : run (FastFive.check .five) 2396 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 2304 2400 := by
  intro i lo hi
  rw [← FastFive.check_eq]
  exact ((join (join (join (join (sound five2304) (join (sound five2308) (sound five2312))) (join (sound five2316) (join (sound five2320) (sound five2324)))) (join (join (sound five2328) (join (sound five2332) (sound five2336))) (join (sound five2340) (join (sound five2344) (sound five2348))))) (join (join (join (sound five2352) (join (sound five2356) (sound five2360))) (join (sound five2364) (join (sound five2368) (sound five2372)))) (join (join (sound five2376) (join (sound five2380) (sound five2384))) (join (sound five2388) (join (sound five2392) (sound five2396)))))) : Span (FastFive.check .five) 2304 2400) i lo hi
end TuranK4Minus.ShapeChecks7.B24
