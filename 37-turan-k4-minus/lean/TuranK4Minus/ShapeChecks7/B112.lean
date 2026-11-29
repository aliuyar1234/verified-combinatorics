import TuranK4Minus.FastGram
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B112
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five10752 : run (FastGram.check) 10752 4 = true := by decide +kernel
private theorem five10756 : run (FastGram.check) 10756 4 = true := by decide +kernel
private theorem five10760 : run (FastGram.check) 10760 4 = true := by decide +kernel
private theorem five10764 : run (FastGram.check) 10764 4 = true := by decide +kernel
private theorem five10768 : run (FastGram.check) 10768 4 = true := by decide +kernel
private theorem five10772 : run (FastGram.check) 10772 4 = true := by decide +kernel
private theorem five10776 : run (FastGram.check) 10776 4 = true := by decide +kernel
private theorem five10780 : run (FastGram.check) 10780 4 = true := by decide +kernel
private theorem five10784 : run (FastGram.check) 10784 4 = true := by decide +kernel
private theorem five10788 : run (FastGram.check) 10788 4 = true := by decide +kernel
private theorem five10792 : run (FastGram.check) 10792 4 = true := by decide +kernel
private theorem five10796 : run (FastGram.check) 10796 4 = true := by decide +kernel
private theorem five10800 : run (FastGram.check) 10800 4 = true := by decide +kernel
private theorem five10804 : run (FastGram.check) 10804 4 = true := by decide +kernel
private theorem five10808 : run (FastGram.check) 10808 4 = true := by decide +kernel
private theorem five10812 : run (FastGram.check) 10812 4 = true := by decide +kernel
private theorem five10816 : run (FastGram.check) 10816 4 = true := by decide +kernel
private theorem five10820 : run (FastGram.check) 10820 4 = true := by decide +kernel
private theorem five10824 : run (FastGram.check) 10824 4 = true := by decide +kernel
private theorem five10828 : run (FastGram.check) 10828 4 = true := by decide +kernel
private theorem five10832 : run (FastGram.check) 10832 4 = true := by decide +kernel
private theorem five10836 : run (FastGram.check) 10836 4 = true := by decide +kernel
private theorem five10840 : run (FastGram.check) 10840 4 = true := by decide +kernel
private theorem five10844 : run (FastGram.check) 10844 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 10752 10848 := by
  intro i lo hi
  rw [← FastGram.check_eq]
  exact ((join (join (join (join (sound five10752) (join (sound five10756) (sound five10760))) (join (sound five10764) (join (sound five10768) (sound five10772)))) (join (join (sound five10776) (join (sound five10780) (sound five10784))) (join (sound five10788) (join (sound five10792) (sound five10796))))) (join (join (join (sound five10800) (join (sound five10804) (sound five10808))) (join (sound five10812) (join (sound five10816) (sound five10820)))) (join (join (sound five10824) (join (sound five10828) (sound five10832))) (join (sound five10836) (join (sound five10840) (sound five10844)))))) : Span (FastGram.check) 10752 10848) i lo hi
end TuranK4Minus.ShapeChecks7.B112
