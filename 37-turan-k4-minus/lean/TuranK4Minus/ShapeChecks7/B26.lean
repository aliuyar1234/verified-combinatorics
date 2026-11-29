import TuranK4Minus.FastFive
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B26
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five2496 : run (FastFive.check .five) 2496 4 = true := by decide +kernel
private theorem five2500 : run (FastFive.check .five) 2500 4 = true := by decide +kernel
private theorem five2504 : run (FastFive.check .five) 2504 4 = true := by decide +kernel
private theorem five2508 : run (FastFive.check .five) 2508 4 = true := by decide +kernel
private theorem five2512 : run (FastFive.check .five) 2512 4 = true := by decide +kernel
private theorem five2516 : run (FastFive.check .five) 2516 4 = true := by decide +kernel
private theorem five2520 : run (FastFive.check .five) 2520 4 = true := by decide +kernel
private theorem five2524 : run (FastFive.check .five) 2524 4 = true := by decide +kernel
private theorem five2528 : run (FastFive.check .five) 2528 4 = true := by decide +kernel
private theorem five2532 : run (FastFive.check .five) 2532 4 = true := by decide +kernel
private theorem five2536 : run (FastFive.check .five) 2536 4 = true := by decide +kernel
private theorem five2540 : run (FastFive.check .five) 2540 4 = true := by decide +kernel
private theorem five2544 : run (FastFive.check .five) 2544 4 = true := by decide +kernel
private theorem five2548 : run (FastFive.check .five) 2548 4 = true := by decide +kernel
private theorem five2552 : run (FastFive.check .five) 2552 4 = true := by decide +kernel
private theorem five2556 : run (FastFive.check .five) 2556 4 = true := by decide +kernel
private theorem five2560 : run (FastFive.check .five) 2560 4 = true := by decide +kernel
private theorem five2564 : run (FastFive.check .five) 2564 4 = true := by decide +kernel
private theorem five2568 : run (FastFive.check .five) 2568 4 = true := by decide +kernel
private theorem five2572 : run (FastFive.check .five) 2572 4 = true := by decide +kernel
private theorem five2576 : run (FastFive.check .five) 2576 4 = true := by decide +kernel
private theorem five2580 : run (FastFive.check .five) 2580 4 = true := by decide +kernel
private theorem five2584 : run (FastFive.check .five) 2584 4 = true := by decide +kernel
private theorem five2588 : run (FastFive.check .five) 2588 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 2496 2592 := by
  intro i lo hi
  rw [← FastFive.check_eq]
  exact ((join (join (join (join (sound five2496) (join (sound five2500) (sound five2504))) (join (sound five2508) (join (sound five2512) (sound five2516)))) (join (join (sound five2520) (join (sound five2524) (sound five2528))) (join (sound five2532) (join (sound five2536) (sound five2540))))) (join (join (join (sound five2544) (join (sound five2548) (sound five2552))) (join (sound five2556) (join (sound five2560) (sound five2564)))) (join (join (sound five2568) (join (sound five2572) (sound five2576))) (join (sound five2580) (join (sound five2584) (sound five2588)))))) : Span (FastFive.check .five) 2496 2592) i lo hi
end TuranK4Minus.ShapeChecks7.B26
