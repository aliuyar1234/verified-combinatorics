import TuranK4Minus.FastGram
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B175
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five16800 : run (FastGram.check) 16800 4 = true := by decide +kernel
private theorem five16804 : run (FastGram.check) 16804 4 = true := by decide +kernel
private theorem five16808 : run (FastGram.check) 16808 4 = true := by decide +kernel
private theorem five16812 : run (FastGram.check) 16812 4 = true := by decide +kernel
private theorem five16816 : run (FastGram.check) 16816 4 = true := by decide +kernel
private theorem five16820 : run (FastGram.check) 16820 4 = true := by decide +kernel
private theorem five16824 : run (FastGram.check) 16824 4 = true := by decide +kernel
private theorem five16828 : run (FastGram.check) 16828 4 = true := by decide +kernel
private theorem five16832 : run (FastGram.check) 16832 4 = true := by decide +kernel
private theorem five16836 : run (FastGram.check) 16836 4 = true := by decide +kernel
private theorem five16840 : run (FastGram.check) 16840 4 = true := by decide +kernel
private theorem five16844 : run (FastGram.check) 16844 4 = true := by decide +kernel
private theorem five16848 : run (FastGram.check) 16848 4 = true := by decide +kernel
private theorem five16852 : run (FastGram.check) 16852 4 = true := by decide +kernel
private theorem five16856 : run (FastGram.check) 16856 4 = true := by decide +kernel
private theorem five16860 : run (FastGram.check) 16860 4 = true := by decide +kernel
private theorem five16864 : run (FastGram.check) 16864 4 = true := by decide +kernel
private theorem five16868 : run (FastGram.check) 16868 4 = true := by decide +kernel
private theorem five16872 : run (FastGram.check) 16872 4 = true := by decide +kernel
private theorem five16876 : run (FastGram.check) 16876 4 = true := by decide +kernel
private theorem five16880 : run (FastGram.check) 16880 4 = true := by decide +kernel
private theorem five16884 : run (FastGram.check) 16884 4 = true := by decide +kernel
private theorem five16888 : run (FastGram.check) 16888 4 = true := by decide +kernel
private theorem five16892 : run (FastGram.check) 16892 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 16800 16896 := by
  intro i lo hi
  rw [← FastGram.check_eq]
  exact ((join (join (join (join (sound five16800) (join (sound five16804) (sound five16808))) (join (sound five16812) (join (sound five16816) (sound five16820)))) (join (join (sound five16824) (join (sound five16828) (sound five16832))) (join (sound five16836) (join (sound five16840) (sound five16844))))) (join (join (join (sound five16848) (join (sound five16852) (sound five16856))) (join (sound five16860) (join (sound five16864) (sound five16868)))) (join (join (sound five16872) (join (sound five16876) (sound five16880))) (join (sound five16884) (join (sound five16888) (sound five16892)))))) : Span (FastGram.check) 16800 16896) i lo hi
end TuranK4Minus.ShapeChecks7.B175
