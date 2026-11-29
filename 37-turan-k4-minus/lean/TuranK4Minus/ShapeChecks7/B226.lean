import TuranK4Minus.FastGram
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B226
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five21696 : run (FastGram.check) 21696 4 = true := by decide +kernel
private theorem five21700 : run (FastGram.check) 21700 4 = true := by decide +kernel
private theorem five21704 : run (FastGram.check) 21704 4 = true := by decide +kernel
private theorem five21708 : run (FastGram.check) 21708 4 = true := by decide +kernel
private theorem five21712 : run (FastGram.check) 21712 4 = true := by decide +kernel
private theorem five21716 : run (FastGram.check) 21716 4 = true := by decide +kernel
private theorem five21720 : run (FastGram.check) 21720 4 = true := by decide +kernel
private theorem five21724 : run (FastGram.check) 21724 4 = true := by decide +kernel
private theorem five21728 : run (FastGram.check) 21728 4 = true := by decide +kernel
private theorem five21732 : run (FastGram.check) 21732 4 = true := by decide +kernel
private theorem five21736 : run (FastGram.check) 21736 4 = true := by decide +kernel
private theorem five21740 : run (FastGram.check) 21740 4 = true := by decide +kernel
private theorem five21744 : run (FastGram.check) 21744 4 = true := by decide +kernel
private theorem five21748 : run (FastGram.check) 21748 4 = true := by decide +kernel
private theorem five21752 : run (FastGram.check) 21752 4 = true := by decide +kernel
private theorem five21756 : run (FastGram.check) 21756 4 = true := by decide +kernel
private theorem five21760 : run (FastGram.check) 21760 4 = true := by decide +kernel
private theorem five21764 : run (FastGram.check) 21764 4 = true := by decide +kernel
private theorem five21768 : run (FastGram.check) 21768 4 = true := by decide +kernel
private theorem five21772 : run (FastGram.check) 21772 4 = true := by decide +kernel
private theorem five21776 : run (FastGram.check) 21776 4 = true := by decide +kernel
private theorem five21780 : run (FastGram.check) 21780 4 = true := by decide +kernel
private theorem five21784 : run (FastGram.check) 21784 4 = true := by decide +kernel
private theorem five21788 : run (FastGram.check) 21788 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 21696 21792 := by
  intro i lo hi
  rw [← FastGram.check_eq]
  exact ((join (join (join (join (sound five21696) (join (sound five21700) (sound five21704))) (join (sound five21708) (join (sound five21712) (sound five21716)))) (join (join (sound five21720) (join (sound five21724) (sound five21728))) (join (sound five21732) (join (sound five21736) (sound five21740))))) (join (join (join (sound five21744) (join (sound five21748) (sound five21752))) (join (sound five21756) (join (sound five21760) (sound five21764)))) (join (join (sound five21768) (join (sound five21772) (sound five21776))) (join (sound five21780) (join (sound five21784) (sound five21788)))))) : Span (FastGram.check) 21696 21792) i lo hi
end TuranK4Minus.ShapeChecks7.B226
