import TuranK4Minus.FastGram
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B185
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five17760 : run (FastGram.check) 17760 4 = true := by decide +kernel
private theorem five17764 : run (FastGram.check) 17764 4 = true := by decide +kernel
private theorem five17768 : run (FastGram.check) 17768 4 = true := by decide +kernel
private theorem five17772 : run (FastGram.check) 17772 4 = true := by decide +kernel
private theorem five17776 : run (FastGram.check) 17776 4 = true := by decide +kernel
private theorem five17780 : run (FastGram.check) 17780 4 = true := by decide +kernel
private theorem five17784 : run (FastGram.check) 17784 4 = true := by decide +kernel
private theorem five17788 : run (FastGram.check) 17788 4 = true := by decide +kernel
private theorem five17792 : run (FastGram.check) 17792 4 = true := by decide +kernel
private theorem five17796 : run (FastGram.check) 17796 4 = true := by decide +kernel
private theorem five17800 : run (FastGram.check) 17800 4 = true := by decide +kernel
private theorem five17804 : run (FastGram.check) 17804 4 = true := by decide +kernel
private theorem five17808 : run (FastGram.check) 17808 4 = true := by decide +kernel
private theorem five17812 : run (FastGram.check) 17812 4 = true := by decide +kernel
private theorem five17816 : run (FastGram.check) 17816 4 = true := by decide +kernel
private theorem five17820 : run (FastGram.check) 17820 4 = true := by decide +kernel
private theorem five17824 : run (FastGram.check) 17824 4 = true := by decide +kernel
private theorem five17828 : run (FastGram.check) 17828 4 = true := by decide +kernel
private theorem five17832 : run (FastGram.check) 17832 4 = true := by decide +kernel
private theorem five17836 : run (FastGram.check) 17836 4 = true := by decide +kernel
private theorem five17840 : run (FastGram.check) 17840 4 = true := by decide +kernel
private theorem five17844 : run (FastGram.check) 17844 4 = true := by decide +kernel
private theorem five17848 : run (FastGram.check) 17848 4 = true := by decide +kernel
private theorem five17852 : run (FastGram.check) 17852 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 17760 17856 := by
  intro i lo hi
  rw [← FastGram.check_eq]
  exact ((join (join (join (join (sound five17760) (join (sound five17764) (sound five17768))) (join (sound five17772) (join (sound five17776) (sound five17780)))) (join (join (sound five17784) (join (sound five17788) (sound five17792))) (join (sound five17796) (join (sound five17800) (sound five17804))))) (join (join (join (sound five17808) (join (sound five17812) (sound five17816))) (join (sound five17820) (join (sound five17824) (sound five17828)))) (join (join (sound five17832) (join (sound five17836) (sound five17840))) (join (sound five17844) (join (sound five17848) (sound five17852)))))) : Span (FastGram.check) 17760 17856) i lo hi
end TuranK4Minus.ShapeChecks7.B185
