import TuranK4Minus.FastFive
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B30
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five2880 : run (FastFive.check .five) 2880 4 = true := by decide +kernel
private theorem five2884 : run (FastFive.check .five) 2884 4 = true := by decide +kernel
private theorem five2888 : run (FastFive.check .five) 2888 4 = true := by decide +kernel
private theorem five2892 : run (FastFive.check .five) 2892 4 = true := by decide +kernel
private theorem five2896 : run (FastFive.check .five) 2896 4 = true := by decide +kernel
private theorem five2900 : run (FastFive.check .five) 2900 4 = true := by decide +kernel
private theorem five2904 : run (FastFive.check .five) 2904 4 = true := by decide +kernel
private theorem five2908 : run (FastFive.check .five) 2908 4 = true := by decide +kernel
private theorem five2912 : run (FastFive.check .five) 2912 4 = true := by decide +kernel
private theorem five2916 : run (FastFive.check .five) 2916 4 = true := by decide +kernel
private theorem five2920 : run (FastFive.check .five) 2920 4 = true := by decide +kernel
private theorem five2924 : run (FastFive.check .five) 2924 4 = true := by decide +kernel
private theorem five2928 : run (FastFive.check .five) 2928 4 = true := by decide +kernel
private theorem five2932 : run (FastFive.check .five) 2932 4 = true := by decide +kernel
private theorem five2936 : run (FastFive.check .five) 2936 4 = true := by decide +kernel
private theorem five2940 : run (FastFive.check .five) 2940 4 = true := by decide +kernel
private theorem five2944 : run (FastFive.check .five) 2944 4 = true := by decide +kernel
private theorem five2948 : run (FastFive.check .five) 2948 4 = true := by decide +kernel
private theorem five2952 : run (FastFive.check .five) 2952 4 = true := by decide +kernel
private theorem five2956 : run (FastFive.check .five) 2956 4 = true := by decide +kernel
private theorem five2960 : run (FastFive.check .five) 2960 4 = true := by decide +kernel
private theorem five2964 : run (FastFive.check .five) 2964 4 = true := by decide +kernel
private theorem five2968 : run (FastFive.check .five) 2968 4 = true := by decide +kernel
private theorem five2972 : run (FastFive.check .five) 2972 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 2880 2976 := by
  intro i lo hi
  rw [← FastFive.check_eq]
  exact ((join (join (join (join (sound five2880) (join (sound five2884) (sound five2888))) (join (sound five2892) (join (sound five2896) (sound five2900)))) (join (join (sound five2904) (join (sound five2908) (sound five2912))) (join (sound five2916) (join (sound five2920) (sound five2924))))) (join (join (join (sound five2928) (join (sound five2932) (sound five2936))) (join (sound five2940) (join (sound five2944) (sound five2948)))) (join (join (sound five2952) (join (sound five2956) (sound five2960))) (join (sound five2964) (join (sound five2968) (sound five2972)))))) : Span (FastFive.check .five) 2880 2976) i lo hi
end TuranK4Minus.ShapeChecks7.B30
