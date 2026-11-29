import TuranK4Minus.FastFive
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B28
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five2688 : run (FastFive.check .five) 2688 4 = true := by decide +kernel
private theorem five2692 : run (FastFive.check .five) 2692 4 = true := by decide +kernel
private theorem five2696 : run (FastFive.check .five) 2696 4 = true := by decide +kernel
private theorem five2700 : run (FastFive.check .five) 2700 4 = true := by decide +kernel
private theorem five2704 : run (FastFive.check .five) 2704 4 = true := by decide +kernel
private theorem five2708 : run (FastFive.check .five) 2708 4 = true := by decide +kernel
private theorem five2712 : run (FastFive.check .five) 2712 4 = true := by decide +kernel
private theorem five2716 : run (FastFive.check .five) 2716 4 = true := by decide +kernel
private theorem five2720 : run (FastFive.check .five) 2720 4 = true := by decide +kernel
private theorem five2724 : run (FastFive.check .five) 2724 4 = true := by decide +kernel
private theorem five2728 : run (FastFive.check .five) 2728 4 = true := by decide +kernel
private theorem five2732 : run (FastFive.check .five) 2732 4 = true := by decide +kernel
private theorem five2736 : run (FastFive.check .five) 2736 4 = true := by decide +kernel
private theorem five2740 : run (FastFive.check .five) 2740 4 = true := by decide +kernel
private theorem five2744 : run (FastFive.check .five) 2744 4 = true := by decide +kernel
private theorem five2748 : run (FastFive.check .five) 2748 4 = true := by decide +kernel
private theorem five2752 : run (FastFive.check .five) 2752 4 = true := by decide +kernel
private theorem five2756 : run (FastFive.check .five) 2756 4 = true := by decide +kernel
private theorem five2760 : run (FastFive.check .five) 2760 4 = true := by decide +kernel
private theorem five2764 : run (FastFive.check .five) 2764 4 = true := by decide +kernel
private theorem five2768 : run (FastFive.check .five) 2768 4 = true := by decide +kernel
private theorem five2772 : run (FastFive.check .five) 2772 4 = true := by decide +kernel
private theorem five2776 : run (FastFive.check .five) 2776 4 = true := by decide +kernel
private theorem five2780 : run (FastFive.check .five) 2780 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 2688 2784 := by
  intro i lo hi
  rw [← FastFive.check_eq]
  exact ((join (join (join (join (sound five2688) (join (sound five2692) (sound five2696))) (join (sound five2700) (join (sound five2704) (sound five2708)))) (join (join (sound five2712) (join (sound five2716) (sound five2720))) (join (sound five2724) (join (sound five2728) (sound five2732))))) (join (join (join (sound five2736) (join (sound five2740) (sound five2744))) (join (sound five2748) (join (sound five2752) (sound five2756)))) (join (join (sound five2760) (join (sound five2764) (sound five2768))) (join (sound five2772) (join (sound five2776) (sound five2780)))))) : Span (FastFive.check .five) 2688 2784) i lo hi
end TuranK4Minus.ShapeChecks7.B28
