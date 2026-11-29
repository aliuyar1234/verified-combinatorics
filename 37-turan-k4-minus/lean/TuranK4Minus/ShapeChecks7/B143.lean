import TuranK4Minus.FastGram
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B143
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five13728 : run (FastGram.check) 13728 4 = true := by decide +kernel
private theorem five13732 : run (FastGram.check) 13732 4 = true := by decide +kernel
private theorem five13736 : run (FastGram.check) 13736 4 = true := by decide +kernel
private theorem five13740 : run (FastGram.check) 13740 4 = true := by decide +kernel
private theorem five13744 : run (FastGram.check) 13744 4 = true := by decide +kernel
private theorem five13748 : run (FastGram.check) 13748 4 = true := by decide +kernel
private theorem five13752 : run (FastGram.check) 13752 4 = true := by decide +kernel
private theorem five13756 : run (FastGram.check) 13756 4 = true := by decide +kernel
private theorem five13760 : run (FastGram.check) 13760 4 = true := by decide +kernel
private theorem five13764 : run (FastGram.check) 13764 4 = true := by decide +kernel
private theorem five13768 : run (FastGram.check) 13768 4 = true := by decide +kernel
private theorem five13772 : run (FastGram.check) 13772 4 = true := by decide +kernel
private theorem five13776 : run (FastGram.check) 13776 4 = true := by decide +kernel
private theorem five13780 : run (FastGram.check) 13780 4 = true := by decide +kernel
private theorem five13784 : run (FastGram.check) 13784 4 = true := by decide +kernel
private theorem five13788 : run (FastGram.check) 13788 4 = true := by decide +kernel
private theorem five13792 : run (FastGram.check) 13792 4 = true := by decide +kernel
private theorem five13796 : run (FastGram.check) 13796 4 = true := by decide +kernel
private theorem five13800 : run (FastGram.check) 13800 4 = true := by decide +kernel
private theorem five13804 : run (FastGram.check) 13804 4 = true := by decide +kernel
private theorem five13808 : run (FastGram.check) 13808 4 = true := by decide +kernel
private theorem five13812 : run (FastGram.check) 13812 4 = true := by decide +kernel
private theorem five13816 : run (FastGram.check) 13816 4 = true := by decide +kernel
private theorem five13820 : run (FastGram.check) 13820 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 13728 13824 := by
  intro i lo hi
  rw [← FastGram.check_eq]
  exact ((join (join (join (join (sound five13728) (join (sound five13732) (sound five13736))) (join (sound five13740) (join (sound five13744) (sound five13748)))) (join (join (sound five13752) (join (sound five13756) (sound five13760))) (join (sound five13764) (join (sound five13768) (sound five13772))))) (join (join (join (sound five13776) (join (sound five13780) (sound five13784))) (join (sound five13788) (join (sound five13792) (sound five13796)))) (join (join (sound five13800) (join (sound five13804) (sound five13808))) (join (sound five13812) (join (sound five13816) (sound five13820)))))) : Span (FastGram.check) 13728 13824) i lo hi
end TuranK4Minus.ShapeChecks7.B143
