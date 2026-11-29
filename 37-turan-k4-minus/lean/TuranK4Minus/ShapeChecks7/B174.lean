import TuranK4Minus.FastGram
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B174
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five16704 : run (FastGram.check) 16704 4 = true := by decide +kernel
private theorem five16708 : run (FastGram.check) 16708 4 = true := by decide +kernel
private theorem five16712 : run (FastGram.check) 16712 4 = true := by decide +kernel
private theorem five16716 : run (FastGram.check) 16716 4 = true := by decide +kernel
private theorem five16720 : run (FastGram.check) 16720 4 = true := by decide +kernel
private theorem five16724 : run (FastGram.check) 16724 4 = true := by decide +kernel
private theorem five16728 : run (FastGram.check) 16728 4 = true := by decide +kernel
private theorem five16732 : run (FastGram.check) 16732 4 = true := by decide +kernel
private theorem five16736 : run (FastGram.check) 16736 4 = true := by decide +kernel
private theorem five16740 : run (FastGram.check) 16740 4 = true := by decide +kernel
private theorem five16744 : run (FastGram.check) 16744 4 = true := by decide +kernel
private theorem five16748 : run (FastGram.check) 16748 4 = true := by decide +kernel
private theorem five16752 : run (FastGram.check) 16752 4 = true := by decide +kernel
private theorem five16756 : run (FastGram.check) 16756 4 = true := by decide +kernel
private theorem five16760 : run (FastGram.check) 16760 4 = true := by decide +kernel
private theorem five16764 : run (FastGram.check) 16764 4 = true := by decide +kernel
private theorem five16768 : run (FastGram.check) 16768 4 = true := by decide +kernel
private theorem five16772 : run (FastGram.check) 16772 4 = true := by decide +kernel
private theorem five16776 : run (FastGram.check) 16776 4 = true := by decide +kernel
private theorem five16780 : run (FastGram.check) 16780 4 = true := by decide +kernel
private theorem five16784 : run (FastGram.check) 16784 4 = true := by decide +kernel
private theorem five16788 : run (FastGram.check) 16788 4 = true := by decide +kernel
private theorem five16792 : run (FastGram.check) 16792 4 = true := by decide +kernel
private theorem five16796 : run (FastGram.check) 16796 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 16704 16800 := by
  intro i lo hi
  rw [← FastGram.check_eq]
  exact ((join (join (join (join (sound five16704) (join (sound five16708) (sound five16712))) (join (sound five16716) (join (sound five16720) (sound five16724)))) (join (join (sound five16728) (join (sound five16732) (sound five16736))) (join (sound five16740) (join (sound five16744) (sound five16748))))) (join (join (join (sound five16752) (join (sound five16756) (sound five16760))) (join (sound five16764) (join (sound five16768) (sound five16772)))) (join (join (sound five16776) (join (sound five16780) (sound five16784))) (join (sound five16788) (join (sound five16792) (sound five16796)))))) : Span (FastGram.check) 16704 16800) i lo hi
end TuranK4Minus.ShapeChecks7.B174
