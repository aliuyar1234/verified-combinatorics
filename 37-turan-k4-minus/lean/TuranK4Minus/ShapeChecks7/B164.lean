import TuranK4Minus.FastGram
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B164
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five15744 : run (FastGram.check) 15744 4 = true := by decide +kernel
private theorem five15748 : run (FastGram.check) 15748 4 = true := by decide +kernel
private theorem five15752 : run (FastGram.check) 15752 4 = true := by decide +kernel
private theorem five15756 : run (FastGram.check) 15756 4 = true := by decide +kernel
private theorem five15760 : run (FastGram.check) 15760 4 = true := by decide +kernel
private theorem five15764 : run (FastGram.check) 15764 4 = true := by decide +kernel
private theorem five15768 : run (FastGram.check) 15768 4 = true := by decide +kernel
private theorem five15772 : run (FastGram.check) 15772 4 = true := by decide +kernel
private theorem five15776 : run (FastGram.check) 15776 4 = true := by decide +kernel
private theorem five15780 : run (FastGram.check) 15780 4 = true := by decide +kernel
private theorem five15784 : run (FastGram.check) 15784 4 = true := by decide +kernel
private theorem five15788 : run (FastGram.check) 15788 4 = true := by decide +kernel
private theorem five15792 : run (FastGram.check) 15792 4 = true := by decide +kernel
private theorem five15796 : run (FastGram.check) 15796 4 = true := by decide +kernel
private theorem five15800 : run (FastGram.check) 15800 4 = true := by decide +kernel
private theorem five15804 : run (FastGram.check) 15804 4 = true := by decide +kernel
private theorem five15808 : run (FastGram.check) 15808 4 = true := by decide +kernel
private theorem five15812 : run (FastGram.check) 15812 4 = true := by decide +kernel
private theorem five15816 : run (FastGram.check) 15816 4 = true := by decide +kernel
private theorem five15820 : run (FastGram.check) 15820 4 = true := by decide +kernel
private theorem five15824 : run (FastGram.check) 15824 4 = true := by decide +kernel
private theorem five15828 : run (FastGram.check) 15828 4 = true := by decide +kernel
private theorem five15832 : run (FastGram.check) 15832 4 = true := by decide +kernel
private theorem five15836 : run (FastGram.check) 15836 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 15744 15840 := by
  intro i lo hi
  rw [← FastGram.check_eq]
  exact ((join (join (join (join (sound five15744) (join (sound five15748) (sound five15752))) (join (sound five15756) (join (sound five15760) (sound five15764)))) (join (join (sound five15768) (join (sound five15772) (sound five15776))) (join (sound five15780) (join (sound five15784) (sound five15788))))) (join (join (join (sound five15792) (join (sound five15796) (sound five15800))) (join (sound five15804) (join (sound five15808) (sound five15812)))) (join (join (sound five15816) (join (sound five15820) (sound five15824))) (join (sound five15828) (join (sound five15832) (sound five15836)))))) : Span (FastGram.check) 15744 15840) i lo hi
end TuranK4Minus.ShapeChecks7.B164
