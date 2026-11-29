import TuranK4Minus.FastGram
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B122
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five11712 : run (FastGram.check) 11712 4 = true := by decide +kernel
private theorem five11716 : run (FastGram.check) 11716 4 = true := by decide +kernel
private theorem five11720 : run (FastGram.check) 11720 4 = true := by decide +kernel
private theorem five11724 : run (FastGram.check) 11724 4 = true := by decide +kernel
private theorem five11728 : run (FastGram.check) 11728 4 = true := by decide +kernel
private theorem five11732 : run (FastGram.check) 11732 4 = true := by decide +kernel
private theorem five11736 : run (FastGram.check) 11736 4 = true := by decide +kernel
private theorem five11740 : run (FastGram.check) 11740 4 = true := by decide +kernel
private theorem five11744 : run (FastGram.check) 11744 4 = true := by decide +kernel
private theorem five11748 : run (FastGram.check) 11748 4 = true := by decide +kernel
private theorem five11752 : run (FastGram.check) 11752 4 = true := by decide +kernel
private theorem five11756 : run (FastGram.check) 11756 4 = true := by decide +kernel
private theorem five11760 : run (FastGram.check) 11760 4 = true := by decide +kernel
private theorem five11764 : run (FastGram.check) 11764 4 = true := by decide +kernel
private theorem five11768 : run (FastGram.check) 11768 4 = true := by decide +kernel
private theorem five11772 : run (FastGram.check) 11772 4 = true := by decide +kernel
private theorem five11776 : run (FastGram.check) 11776 4 = true := by decide +kernel
private theorem five11780 : run (FastGram.check) 11780 4 = true := by decide +kernel
private theorem five11784 : run (FastGram.check) 11784 4 = true := by decide +kernel
private theorem five11788 : run (FastGram.check) 11788 4 = true := by decide +kernel
private theorem five11792 : run (FastGram.check) 11792 4 = true := by decide +kernel
private theorem five11796 : run (FastGram.check) 11796 4 = true := by decide +kernel
private theorem five11800 : run (FastGram.check) 11800 4 = true := by decide +kernel
private theorem five11804 : run (FastGram.check) 11804 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 11712 11808 := by
  intro i lo hi
  rw [← FastGram.check_eq]
  exact ((join (join (join (join (sound five11712) (join (sound five11716) (sound five11720))) (join (sound five11724) (join (sound five11728) (sound five11732)))) (join (join (sound five11736) (join (sound five11740) (sound five11744))) (join (sound five11748) (join (sound five11752) (sound five11756))))) (join (join (join (sound five11760) (join (sound five11764) (sound five11768))) (join (sound five11772) (join (sound five11776) (sound five11780)))) (join (join (sound five11784) (join (sound five11788) (sound five11792))) (join (sound five11796) (join (sound five11800) (sound five11804)))))) : Span (FastGram.check) 11712 11808) i lo hi
end TuranK4Minus.ShapeChecks7.B122
