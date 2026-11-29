import TuranK4Minus.FastFive
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B29
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five2784 : run (FastFive.check .five) 2784 4 = true := by decide +kernel
private theorem five2788 : run (FastFive.check .five) 2788 4 = true := by decide +kernel
private theorem five2792 : run (FastFive.check .five) 2792 4 = true := by decide +kernel
private theorem five2796 : run (FastFive.check .five) 2796 4 = true := by decide +kernel
private theorem five2800 : run (FastFive.check .five) 2800 4 = true := by decide +kernel
private theorem five2804 : run (FastFive.check .five) 2804 4 = true := by decide +kernel
private theorem five2808 : run (FastFive.check .five) 2808 4 = true := by decide +kernel
private theorem five2812 : run (FastFive.check .five) 2812 4 = true := by decide +kernel
private theorem five2816 : run (FastFive.check .five) 2816 4 = true := by decide +kernel
private theorem five2820 : run (FastFive.check .five) 2820 4 = true := by decide +kernel
private theorem five2824 : run (FastFive.check .five) 2824 4 = true := by decide +kernel
private theorem five2828 : run (FastFive.check .five) 2828 4 = true := by decide +kernel
private theorem five2832 : run (FastFive.check .five) 2832 4 = true := by decide +kernel
private theorem five2836 : run (FastFive.check .five) 2836 4 = true := by decide +kernel
private theorem five2840 : run (FastFive.check .five) 2840 4 = true := by decide +kernel
private theorem five2844 : run (FastFive.check .five) 2844 4 = true := by decide +kernel
private theorem five2848 : run (FastFive.check .five) 2848 4 = true := by decide +kernel
private theorem five2852 : run (FastFive.check .five) 2852 4 = true := by decide +kernel
private theorem five2856 : run (FastFive.check .five) 2856 4 = true := by decide +kernel
private theorem five2860 : run (FastFive.check .five) 2860 4 = true := by decide +kernel
private theorem five2864 : run (FastFive.check .five) 2864 4 = true := by decide +kernel
private theorem five2868 : run (FastFive.check .five) 2868 4 = true := by decide +kernel
private theorem five2872 : run (FastFive.check .five) 2872 4 = true := by decide +kernel
private theorem five2876 : run (FastFive.check .five) 2876 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 2784 2880 := by
  intro i lo hi
  rw [← FastFive.check_eq]
  exact ((join (join (join (join (sound five2784) (join (sound five2788) (sound five2792))) (join (sound five2796) (join (sound five2800) (sound five2804)))) (join (join (sound five2808) (join (sound five2812) (sound five2816))) (join (sound five2820) (join (sound five2824) (sound five2828))))) (join (join (join (sound five2832) (join (sound five2836) (sound five2840))) (join (sound five2844) (join (sound five2848) (sound five2852)))) (join (join (sound five2856) (join (sound five2860) (sound five2864))) (join (sound five2868) (join (sound five2872) (sound five2876)))))) : Span (FastFive.check .five) 2784 2880) i lo hi
end TuranK4Minus.ShapeChecks7.B29
