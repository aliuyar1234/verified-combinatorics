import TuranK4Minus.FastGram
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B101
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five9696 : run (FastGram.check) 9696 4 = true := by decide +kernel
private theorem five9700 : run (FastGram.check) 9700 4 = true := by decide +kernel
private theorem five9704 : run (FastGram.check) 9704 4 = true := by decide +kernel
private theorem five9708 : run (FastGram.check) 9708 4 = true := by decide +kernel
private theorem five9712 : run (FastGram.check) 9712 4 = true := by decide +kernel
private theorem five9716 : run (FastGram.check) 9716 4 = true := by decide +kernel
private theorem five9720 : run (FastGram.check) 9720 4 = true := by decide +kernel
private theorem five9724 : run (FastGram.check) 9724 4 = true := by decide +kernel
private theorem five9728 : run (FastGram.check) 9728 4 = true := by decide +kernel
private theorem five9732 : run (FastGram.check) 9732 4 = true := by decide +kernel
private theorem five9736 : run (FastGram.check) 9736 4 = true := by decide +kernel
private theorem five9740 : run (FastGram.check) 9740 4 = true := by decide +kernel
private theorem five9744 : run (FastGram.check) 9744 4 = true := by decide +kernel
private theorem five9748 : run (FastGram.check) 9748 4 = true := by decide +kernel
private theorem five9752 : run (FastGram.check) 9752 4 = true := by decide +kernel
private theorem five9756 : run (FastGram.check) 9756 4 = true := by decide +kernel
private theorem five9760 : run (FastGram.check) 9760 4 = true := by decide +kernel
private theorem five9764 : run (FastGram.check) 9764 4 = true := by decide +kernel
private theorem five9768 : run (FastGram.check) 9768 4 = true := by decide +kernel
private theorem five9772 : run (FastGram.check) 9772 4 = true := by decide +kernel
private theorem five9776 : run (FastGram.check) 9776 4 = true := by decide +kernel
private theorem five9780 : run (FastGram.check) 9780 4 = true := by decide +kernel
private theorem five9784 : run (FastGram.check) 9784 4 = true := by decide +kernel
private theorem five9788 : run (FastGram.check) 9788 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 9696 9792 := by
  intro i lo hi
  rw [← FastGram.check_eq]
  exact ((join (join (join (join (sound five9696) (join (sound five9700) (sound five9704))) (join (sound five9708) (join (sound five9712) (sound five9716)))) (join (join (sound five9720) (join (sound five9724) (sound five9728))) (join (sound five9732) (join (sound five9736) (sound five9740))))) (join (join (join (sound five9744) (join (sound five9748) (sound five9752))) (join (sound five9756) (join (sound five9760) (sound five9764)))) (join (join (sound five9768) (join (sound five9772) (sound five9776))) (join (sound five9780) (join (sound five9784) (sound five9788)))))) : Span (FastGram.check) 9696 9792) i lo hi
end TuranK4Minus.ShapeChecks7.B101
