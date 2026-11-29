import TuranK4Minus.JointEval
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.JointShapeChecks7.B18
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five2304 : run (JointEval.check .five) 2304 4 = true := by decide +kernel
private theorem five2308 : run (JointEval.check .five) 2308 4 = true := by decide +kernel
private theorem five2312 : run (JointEval.check .five) 2312 4 = true := by decide +kernel
private theorem five2316 : run (JointEval.check .five) 2316 4 = true := by decide +kernel
private theorem five2320 : run (JointEval.check .five) 2320 4 = true := by decide +kernel
private theorem five2324 : run (JointEval.check .five) 2324 4 = true := by decide +kernel
private theorem five2328 : run (JointEval.check .five) 2328 4 = true := by decide +kernel
private theorem five2332 : run (JointEval.check .five) 2332 4 = true := by decide +kernel
private theorem five2336 : run (JointEval.check .five) 2336 4 = true := by decide +kernel
private theorem five2340 : run (JointEval.check .five) 2340 4 = true := by decide +kernel
private theorem five2344 : run (JointEval.check .five) 2344 4 = true := by decide +kernel
private theorem five2348 : run (JointEval.check .five) 2348 4 = true := by decide +kernel
private theorem five2352 : run (JointEval.check .five) 2352 4 = true := by decide +kernel
private theorem five2356 : run (JointEval.check .five) 2356 4 = true := by decide +kernel
private theorem five2360 : run (JointEval.check .five) 2360 4 = true := by decide +kernel
private theorem five2364 : run (JointEval.check .five) 2364 4 = true := by decide +kernel
private theorem five2368 : run (JointEval.check .five) 2368 4 = true := by decide +kernel
private theorem five2372 : run (JointEval.check .five) 2372 4 = true := by decide +kernel
private theorem five2376 : run (JointEval.check .five) 2376 4 = true := by decide +kernel
private theorem five2380 : run (JointEval.check .five) 2380 4 = true := by decide +kernel
private theorem five2384 : run (JointEval.check .five) 2384 4 = true := by decide +kernel
private theorem five2388 : run (JointEval.check .five) 2388 4 = true := by decide +kernel
private theorem five2392 : run (JointEval.check .five) 2392 4 = true := by decide +kernel
private theorem five2396 : run (JointEval.check .five) 2396 4 = true := by decide +kernel
private theorem five2400 : run (JointEval.check .five) 2400 4 = true := by decide +kernel
private theorem five2404 : run (JointEval.check .five) 2404 4 = true := by decide +kernel
private theorem five2408 : run (JointEval.check .five) 2408 4 = true := by decide +kernel
private theorem five2412 : run (JointEval.check .five) 2412 4 = true := by decide +kernel
private theorem five2416 : run (JointEval.check .five) 2416 4 = true := by decide +kernel
private theorem five2420 : run (JointEval.check .five) 2420 4 = true := by decide +kernel
private theorem five2424 : run (JointEval.check .five) 2424 4 = true := by decide +kernel
private theorem five2428 : run (JointEval.check .five) 2428 4 = true := by decide +kernel
theorem five : Span (JointEval.check .five) 2304 2432 := (join (join (join (join (join (sound five2304) (sound five2308)) (join (sound five2312) (sound five2316))) (join (join (sound five2320) (sound five2324)) (join (sound five2328) (sound five2332)))) (join (join (join (sound five2336) (sound five2340)) (join (sound five2344) (sound five2348))) (join (join (sound five2352) (sound five2356)) (join (sound five2360) (sound five2364))))) (join (join (join (join (sound five2368) (sound five2372)) (join (sound five2376) (sound five2380))) (join (join (sound five2384) (sound five2388)) (join (sound five2392) (sound five2396)))) (join (join (join (sound five2400) (sound five2404)) (join (sound five2408) (sound five2412))) (join (join (sound five2416) (sound five2420)) (join (sound five2424) (sound five2428))))))
end TuranK4Minus.JointShapeChecks7.B18
