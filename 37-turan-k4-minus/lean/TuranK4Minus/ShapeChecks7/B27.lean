import TuranK4Minus.FastFive
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B27
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five2592 : run (FastFive.check .five) 2592 4 = true := by decide +kernel
private theorem five2596 : run (FastFive.check .five) 2596 4 = true := by decide +kernel
private theorem five2600 : run (FastFive.check .five) 2600 4 = true := by decide +kernel
private theorem five2604 : run (FastFive.check .five) 2604 4 = true := by decide +kernel
private theorem five2608 : run (FastFive.check .five) 2608 4 = true := by decide +kernel
private theorem five2612 : run (FastFive.check .five) 2612 4 = true := by decide +kernel
private theorem five2616 : run (FastFive.check .five) 2616 4 = true := by decide +kernel
private theorem five2620 : run (FastFive.check .five) 2620 4 = true := by decide +kernel
private theorem five2624 : run (FastFive.check .five) 2624 4 = true := by decide +kernel
private theorem five2628 : run (FastFive.check .five) 2628 4 = true := by decide +kernel
private theorem five2632 : run (FastFive.check .five) 2632 4 = true := by decide +kernel
private theorem five2636 : run (FastFive.check .five) 2636 4 = true := by decide +kernel
private theorem five2640 : run (FastFive.check .five) 2640 4 = true := by decide +kernel
private theorem five2644 : run (FastFive.check .five) 2644 4 = true := by decide +kernel
private theorem five2648 : run (FastFive.check .five) 2648 4 = true := by decide +kernel
private theorem five2652 : run (FastFive.check .five) 2652 4 = true := by decide +kernel
private theorem five2656 : run (FastFive.check .five) 2656 4 = true := by decide +kernel
private theorem five2660 : run (FastFive.check .five) 2660 4 = true := by decide +kernel
private theorem five2664 : run (FastFive.check .five) 2664 4 = true := by decide +kernel
private theorem five2668 : run (FastFive.check .five) 2668 4 = true := by decide +kernel
private theorem five2672 : run (FastFive.check .five) 2672 4 = true := by decide +kernel
private theorem five2676 : run (FastFive.check .five) 2676 4 = true := by decide +kernel
private theorem five2680 : run (FastFive.check .five) 2680 4 = true := by decide +kernel
private theorem five2684 : run (FastFive.check .five) 2684 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 2592 2688 := by
  intro i lo hi
  rw [← FastFive.check_eq]
  exact ((join (join (join (join (sound five2592) (join (sound five2596) (sound five2600))) (join (sound five2604) (join (sound five2608) (sound five2612)))) (join (join (sound five2616) (join (sound five2620) (sound five2624))) (join (sound five2628) (join (sound five2632) (sound five2636))))) (join (join (join (sound five2640) (join (sound five2644) (sound five2648))) (join (sound five2652) (join (sound five2656) (sound five2660)))) (join (join (sound five2664) (join (sound five2668) (sound five2672))) (join (sound five2676) (join (sound five2680) (sound five2684)))))) : Span (FastFive.check .five) 2592 2688) i lo hi
end TuranK4Minus.ShapeChecks7.B27
