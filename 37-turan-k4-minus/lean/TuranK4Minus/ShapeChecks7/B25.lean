import TuranK4Minus.FastFive
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B25
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five2400 : run (FastFive.check .five) 2400 4 = true := by decide +kernel
private theorem five2404 : run (FastFive.check .five) 2404 4 = true := by decide +kernel
private theorem five2408 : run (FastFive.check .five) 2408 4 = true := by decide +kernel
private theorem five2412 : run (FastFive.check .five) 2412 4 = true := by decide +kernel
private theorem five2416 : run (FastFive.check .five) 2416 4 = true := by decide +kernel
private theorem five2420 : run (FastFive.check .five) 2420 4 = true := by decide +kernel
private theorem five2424 : run (FastFive.check .five) 2424 4 = true := by decide +kernel
private theorem five2428 : run (FastFive.check .five) 2428 4 = true := by decide +kernel
private theorem five2432 : run (FastFive.check .five) 2432 4 = true := by decide +kernel
private theorem five2436 : run (FastFive.check .five) 2436 4 = true := by decide +kernel
private theorem five2440 : run (FastFive.check .five) 2440 4 = true := by decide +kernel
private theorem five2444 : run (FastFive.check .five) 2444 4 = true := by decide +kernel
private theorem five2448 : run (FastFive.check .five) 2448 4 = true := by decide +kernel
private theorem five2452 : run (FastFive.check .five) 2452 4 = true := by decide +kernel
private theorem five2456 : run (FastFive.check .five) 2456 4 = true := by decide +kernel
private theorem five2460 : run (FastFive.check .five) 2460 4 = true := by decide +kernel
private theorem five2464 : run (FastFive.check .five) 2464 4 = true := by decide +kernel
private theorem five2468 : run (FastFive.check .five) 2468 4 = true := by decide +kernel
private theorem five2472 : run (FastFive.check .five) 2472 4 = true := by decide +kernel
private theorem five2476 : run (FastFive.check .five) 2476 4 = true := by decide +kernel
private theorem five2480 : run (FastFive.check .five) 2480 4 = true := by decide +kernel
private theorem five2484 : run (FastFive.check .five) 2484 4 = true := by decide +kernel
private theorem five2488 : run (FastFive.check .five) 2488 4 = true := by decide +kernel
private theorem five2492 : run (FastFive.check .five) 2492 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 2400 2496 := by
  intro i lo hi
  rw [← FastFive.check_eq]
  exact ((join (join (join (join (sound five2400) (join (sound five2404) (sound five2408))) (join (sound five2412) (join (sound five2416) (sound five2420)))) (join (join (sound five2424) (join (sound five2428) (sound five2432))) (join (sound five2436) (join (sound five2440) (sound five2444))))) (join (join (join (sound five2448) (join (sound five2452) (sound five2456))) (join (sound five2460) (join (sound five2464) (sound five2468)))) (join (join (sound five2472) (join (sound five2476) (sound five2480))) (join (sound five2484) (join (sound five2488) (sound five2492)))))) : Span (FastFive.check .five) 2400 2496) i lo hi
end TuranK4Minus.ShapeChecks7.B25
