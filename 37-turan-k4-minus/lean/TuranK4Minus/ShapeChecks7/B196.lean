import TuranK4Minus.FastGram
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B196
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five18816 : run (FastGram.check) 18816 4 = true := by decide +kernel
private theorem five18820 : run (FastGram.check) 18820 4 = true := by decide +kernel
private theorem five18824 : run (FastGram.check) 18824 4 = true := by decide +kernel
private theorem five18828 : run (FastGram.check) 18828 4 = true := by decide +kernel
private theorem five18832 : run (FastGram.check) 18832 4 = true := by decide +kernel
private theorem five18836 : run (FastGram.check) 18836 4 = true := by decide +kernel
private theorem five18840 : run (FastGram.check) 18840 4 = true := by decide +kernel
private theorem five18844 : run (FastGram.check) 18844 4 = true := by decide +kernel
private theorem five18848 : run (FastGram.check) 18848 4 = true := by decide +kernel
private theorem five18852 : run (FastGram.check) 18852 4 = true := by decide +kernel
private theorem five18856 : run (FastGram.check) 18856 4 = true := by decide +kernel
private theorem five18860 : run (FastGram.check) 18860 4 = true := by decide +kernel
private theorem five18864 : run (FastGram.check) 18864 4 = true := by decide +kernel
private theorem five18868 : run (FastGram.check) 18868 4 = true := by decide +kernel
private theorem five18872 : run (FastGram.check) 18872 4 = true := by decide +kernel
private theorem five18876 : run (FastGram.check) 18876 4 = true := by decide +kernel
private theorem five18880 : run (FastGram.check) 18880 4 = true := by decide +kernel
private theorem five18884 : run (FastGram.check) 18884 4 = true := by decide +kernel
private theorem five18888 : run (FastGram.check) 18888 4 = true := by decide +kernel
private theorem five18892 : run (FastGram.check) 18892 4 = true := by decide +kernel
private theorem five18896 : run (FastGram.check) 18896 4 = true := by decide +kernel
private theorem five18900 : run (FastGram.check) 18900 4 = true := by decide +kernel
private theorem five18904 : run (FastGram.check) 18904 4 = true := by decide +kernel
private theorem five18908 : run (FastGram.check) 18908 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 18816 18912 := by
  intro i lo hi
  rw [← FastGram.check_eq]
  exact ((join (join (join (join (sound five18816) (join (sound five18820) (sound five18824))) (join (sound five18828) (join (sound five18832) (sound five18836)))) (join (join (sound five18840) (join (sound five18844) (sound five18848))) (join (sound five18852) (join (sound five18856) (sound five18860))))) (join (join (join (sound five18864) (join (sound five18868) (sound five18872))) (join (sound five18876) (join (sound five18880) (sound five18884)))) (join (join (sound five18888) (join (sound five18892) (sound five18896))) (join (sound five18900) (join (sound five18904) (sound five18908)))))) : Span (FastGram.check) 18816 18912) i lo hi
end TuranK4Minus.ShapeChecks7.B196
