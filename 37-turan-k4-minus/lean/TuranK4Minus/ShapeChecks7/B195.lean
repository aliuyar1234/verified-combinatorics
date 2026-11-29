import TuranK4Minus.FastGram
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B195
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five18720 : run (FastGram.check) 18720 4 = true := by decide +kernel
private theorem five18724 : run (FastGram.check) 18724 4 = true := by decide +kernel
private theorem five18728 : run (FastGram.check) 18728 4 = true := by decide +kernel
private theorem five18732 : run (FastGram.check) 18732 4 = true := by decide +kernel
private theorem five18736 : run (FastGram.check) 18736 4 = true := by decide +kernel
private theorem five18740 : run (FastGram.check) 18740 4 = true := by decide +kernel
private theorem five18744 : run (FastGram.check) 18744 4 = true := by decide +kernel
private theorem five18748 : run (FastGram.check) 18748 4 = true := by decide +kernel
private theorem five18752 : run (FastGram.check) 18752 4 = true := by decide +kernel
private theorem five18756 : run (FastGram.check) 18756 4 = true := by decide +kernel
private theorem five18760 : run (FastGram.check) 18760 4 = true := by decide +kernel
private theorem five18764 : run (FastGram.check) 18764 4 = true := by decide +kernel
private theorem five18768 : run (FastGram.check) 18768 4 = true := by decide +kernel
private theorem five18772 : run (FastGram.check) 18772 4 = true := by decide +kernel
private theorem five18776 : run (FastGram.check) 18776 4 = true := by decide +kernel
private theorem five18780 : run (FastGram.check) 18780 4 = true := by decide +kernel
private theorem five18784 : run (FastGram.check) 18784 4 = true := by decide +kernel
private theorem five18788 : run (FastGram.check) 18788 4 = true := by decide +kernel
private theorem five18792 : run (FastGram.check) 18792 4 = true := by decide +kernel
private theorem five18796 : run (FastGram.check) 18796 4 = true := by decide +kernel
private theorem five18800 : run (FastGram.check) 18800 4 = true := by decide +kernel
private theorem five18804 : run (FastGram.check) 18804 4 = true := by decide +kernel
private theorem five18808 : run (FastGram.check) 18808 4 = true := by decide +kernel
private theorem five18812 : run (FastGram.check) 18812 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 18720 18816 := by
  intro i lo hi
  rw [← FastGram.check_eq]
  exact ((join (join (join (join (sound five18720) (join (sound five18724) (sound five18728))) (join (sound five18732) (join (sound five18736) (sound five18740)))) (join (join (sound five18744) (join (sound five18748) (sound five18752))) (join (sound five18756) (join (sound five18760) (sound five18764))))) (join (join (join (sound five18768) (join (sound five18772) (sound five18776))) (join (sound five18780) (join (sound five18784) (sound five18788)))) (join (join (sound five18792) (join (sound five18796) (sound five18800))) (join (sound five18804) (join (sound five18808) (sound five18812)))))) : Span (FastGram.check) 18720 18816) i lo hi
end TuranK4Minus.ShapeChecks7.B195
