import TuranK4Minus.FastGram
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B216
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five20736 : run (FastGram.check) 20736 4 = true := by decide +kernel
private theorem five20740 : run (FastGram.check) 20740 4 = true := by decide +kernel
private theorem five20744 : run (FastGram.check) 20744 4 = true := by decide +kernel
private theorem five20748 : run (FastGram.check) 20748 4 = true := by decide +kernel
private theorem five20752 : run (FastGram.check) 20752 4 = true := by decide +kernel
private theorem five20756 : run (FastGram.check) 20756 4 = true := by decide +kernel
private theorem five20760 : run (FastGram.check) 20760 4 = true := by decide +kernel
private theorem five20764 : run (FastGram.check) 20764 4 = true := by decide +kernel
private theorem five20768 : run (FastGram.check) 20768 4 = true := by decide +kernel
private theorem five20772 : run (FastGram.check) 20772 4 = true := by decide +kernel
private theorem five20776 : run (FastGram.check) 20776 4 = true := by decide +kernel
private theorem five20780 : run (FastGram.check) 20780 4 = true := by decide +kernel
private theorem five20784 : run (FastGram.check) 20784 4 = true := by decide +kernel
private theorem five20788 : run (FastGram.check) 20788 4 = true := by decide +kernel
private theorem five20792 : run (FastGram.check) 20792 4 = true := by decide +kernel
private theorem five20796 : run (FastGram.check) 20796 4 = true := by decide +kernel
private theorem five20800 : run (FastGram.check) 20800 4 = true := by decide +kernel
private theorem five20804 : run (FastGram.check) 20804 4 = true := by decide +kernel
private theorem five20808 : run (FastGram.check) 20808 4 = true := by decide +kernel
private theorem five20812 : run (FastGram.check) 20812 4 = true := by decide +kernel
private theorem five20816 : run (FastGram.check) 20816 4 = true := by decide +kernel
private theorem five20820 : run (FastGram.check) 20820 4 = true := by decide +kernel
private theorem five20824 : run (FastGram.check) 20824 4 = true := by decide +kernel
private theorem five20828 : run (FastGram.check) 20828 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 20736 20832 := by
  intro i lo hi
  rw [← FastGram.check_eq]
  exact ((join (join (join (join (sound five20736) (join (sound five20740) (sound five20744))) (join (sound five20748) (join (sound five20752) (sound five20756)))) (join (join (sound five20760) (join (sound five20764) (sound five20768))) (join (sound five20772) (join (sound five20776) (sound five20780))))) (join (join (join (sound five20784) (join (sound five20788) (sound five20792))) (join (sound five20796) (join (sound five20800) (sound five20804)))) (join (join (sound five20808) (join (sound five20812) (sound five20816))) (join (sound five20820) (join (sound five20824) (sound five20828)))))) : Span (FastGram.check) 20736 20832) i lo hi
end TuranK4Minus.ShapeChecks7.B216
