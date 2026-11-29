import TuranK4Minus.FastGram
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B206
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five19776 : run (FastGram.check) 19776 4 = true := by decide +kernel
private theorem five19780 : run (FastGram.check) 19780 4 = true := by decide +kernel
private theorem five19784 : run (FastGram.check) 19784 4 = true := by decide +kernel
private theorem five19788 : run (FastGram.check) 19788 4 = true := by decide +kernel
private theorem five19792 : run (FastGram.check) 19792 4 = true := by decide +kernel
private theorem five19796 : run (FastGram.check) 19796 4 = true := by decide +kernel
private theorem five19800 : run (FastGram.check) 19800 4 = true := by decide +kernel
private theorem five19804 : run (FastGram.check) 19804 4 = true := by decide +kernel
private theorem five19808 : run (FastGram.check) 19808 4 = true := by decide +kernel
private theorem five19812 : run (FastGram.check) 19812 4 = true := by decide +kernel
private theorem five19816 : run (FastGram.check) 19816 4 = true := by decide +kernel
private theorem five19820 : run (FastGram.check) 19820 4 = true := by decide +kernel
private theorem five19824 : run (FastGram.check) 19824 4 = true := by decide +kernel
private theorem five19828 : run (FastGram.check) 19828 4 = true := by decide +kernel
private theorem five19832 : run (FastGram.check) 19832 4 = true := by decide +kernel
private theorem five19836 : run (FastGram.check) 19836 4 = true := by decide +kernel
private theorem five19840 : run (FastGram.check) 19840 4 = true := by decide +kernel
private theorem five19844 : run (FastGram.check) 19844 4 = true := by decide +kernel
private theorem five19848 : run (FastGram.check) 19848 4 = true := by decide +kernel
private theorem five19852 : run (FastGram.check) 19852 4 = true := by decide +kernel
private theorem five19856 : run (FastGram.check) 19856 4 = true := by decide +kernel
private theorem five19860 : run (FastGram.check) 19860 4 = true := by decide +kernel
private theorem five19864 : run (FastGram.check) 19864 4 = true := by decide +kernel
private theorem five19868 : run (FastGram.check) 19868 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 19776 19872 := by
  intro i lo hi
  rw [← FastGram.check_eq]
  exact ((join (join (join (join (sound five19776) (join (sound five19780) (sound five19784))) (join (sound five19788) (join (sound five19792) (sound five19796)))) (join (join (sound five19800) (join (sound five19804) (sound five19808))) (join (sound five19812) (join (sound five19816) (sound five19820))))) (join (join (join (sound five19824) (join (sound five19828) (sound five19832))) (join (sound five19836) (join (sound five19840) (sound five19844)))) (join (join (sound five19848) (join (sound five19852) (sound five19856))) (join (sound five19860) (join (sound five19864) (sound five19868)))))) : Span (FastGram.check) 19776 19872) i lo hi
end TuranK4Minus.ShapeChecks7.B206
