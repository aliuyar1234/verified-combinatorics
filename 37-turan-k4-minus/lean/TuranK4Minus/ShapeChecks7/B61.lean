import TuranK4Minus.FastFive
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B61
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five5856 : run (FastFive.check .five) 5856 4 = true := by decide +kernel
private theorem five5860 : run (FastFive.check .five) 5860 4 = true := by decide +kernel
private theorem five5864 : run (FastFive.check .five) 5864 4 = true := by decide +kernel
private theorem five5868 : run (FastFive.check .five) 5868 4 = true := by decide +kernel
private theorem five5872 : run (FastFive.check .five) 5872 4 = true := by decide +kernel
private theorem five5876 : run (FastFive.check .five) 5876 4 = true := by decide +kernel
private theorem five5880 : run (FastFive.check .five) 5880 4 = true := by decide +kernel
private theorem five5884 : run (FastFive.check .five) 5884 4 = true := by decide +kernel
private theorem five5888 : run (FastFive.check .five) 5888 4 = true := by decide +kernel
private theorem five5892 : run (FastFive.check .five) 5892 4 = true := by decide +kernel
private theorem five5896 : run (FastFive.check .five) 5896 4 = true := by decide +kernel
private theorem five5900 : run (FastFive.check .five) 5900 4 = true := by decide +kernel
private theorem five5904 : run (FastFive.check .five) 5904 4 = true := by decide +kernel
private theorem five5908 : run (FastFive.check .five) 5908 4 = true := by decide +kernel
private theorem five5912 : run (FastFive.check .five) 5912 4 = true := by decide +kernel
private theorem five5916 : run (FastFive.check .five) 5916 4 = true := by decide +kernel
private theorem five5920 : run (FastFive.check .five) 5920 4 = true := by decide +kernel
private theorem five5924 : run (FastFive.check .five) 5924 4 = true := by decide +kernel
private theorem five5928 : run (FastFive.check .five) 5928 4 = true := by decide +kernel
private theorem five5932 : run (FastFive.check .five) 5932 4 = true := by decide +kernel
private theorem five5936 : run (FastFive.check .five) 5936 4 = true := by decide +kernel
private theorem five5940 : run (FastFive.check .five) 5940 4 = true := by decide +kernel
private theorem five5944 : run (FastFive.check .five) 5944 4 = true := by decide +kernel
private theorem five5948 : run (FastFive.check .five) 5948 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 5856 5952 := by
  intro i lo hi
  rw [← FastFive.check_eq]
  exact ((join (join (join (join (sound five5856) (join (sound five5860) (sound five5864))) (join (sound five5868) (join (sound five5872) (sound five5876)))) (join (join (sound five5880) (join (sound five5884) (sound five5888))) (join (sound five5892) (join (sound five5896) (sound five5900))))) (join (join (join (sound five5904) (join (sound five5908) (sound five5912))) (join (sound five5916) (join (sound five5920) (sound five5924)))) (join (join (sound five5928) (join (sound five5932) (sound five5936))) (join (sound five5940) (join (sound five5944) (sound five5948)))))) : Span (FastFive.check .five) 5856 5952) i lo hi
end TuranK4Minus.ShapeChecks7.B61
