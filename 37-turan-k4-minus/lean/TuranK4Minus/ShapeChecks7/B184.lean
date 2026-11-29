import TuranK4Minus.FastGram
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B184
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five17664 : run (FastGram.check) 17664 4 = true := by decide +kernel
private theorem five17668 : run (FastGram.check) 17668 4 = true := by decide +kernel
private theorem five17672 : run (FastGram.check) 17672 4 = true := by decide +kernel
private theorem five17676 : run (FastGram.check) 17676 4 = true := by decide +kernel
private theorem five17680 : run (FastGram.check) 17680 4 = true := by decide +kernel
private theorem five17684 : run (FastGram.check) 17684 4 = true := by decide +kernel
private theorem five17688 : run (FastGram.check) 17688 4 = true := by decide +kernel
private theorem five17692 : run (FastGram.check) 17692 4 = true := by decide +kernel
private theorem five17696 : run (FastGram.check) 17696 4 = true := by decide +kernel
private theorem five17700 : run (FastGram.check) 17700 4 = true := by decide +kernel
private theorem five17704 : run (FastGram.check) 17704 4 = true := by decide +kernel
private theorem five17708 : run (FastGram.check) 17708 4 = true := by decide +kernel
private theorem five17712 : run (FastGram.check) 17712 4 = true := by decide +kernel
private theorem five17716 : run (FastGram.check) 17716 4 = true := by decide +kernel
private theorem five17720 : run (FastGram.check) 17720 4 = true := by decide +kernel
private theorem five17724 : run (FastGram.check) 17724 4 = true := by decide +kernel
private theorem five17728 : run (FastGram.check) 17728 4 = true := by decide +kernel
private theorem five17732 : run (FastGram.check) 17732 4 = true := by decide +kernel
private theorem five17736 : run (FastGram.check) 17736 4 = true := by decide +kernel
private theorem five17740 : run (FastGram.check) 17740 4 = true := by decide +kernel
private theorem five17744 : run (FastGram.check) 17744 4 = true := by decide +kernel
private theorem five17748 : run (FastGram.check) 17748 4 = true := by decide +kernel
private theorem five17752 : run (FastGram.check) 17752 4 = true := by decide +kernel
private theorem five17756 : run (FastGram.check) 17756 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 17664 17760 := by
  intro i lo hi
  rw [← FastGram.check_eq]
  exact ((join (join (join (join (sound five17664) (join (sound five17668) (sound five17672))) (join (sound five17676) (join (sound five17680) (sound five17684)))) (join (join (sound five17688) (join (sound five17692) (sound five17696))) (join (sound five17700) (join (sound five17704) (sound five17708))))) (join (join (join (sound five17712) (join (sound five17716) (sound five17720))) (join (sound five17724) (join (sound five17728) (sound five17732)))) (join (join (sound five17736) (join (sound five17740) (sound five17744))) (join (sound five17748) (join (sound five17752) (sound five17756)))))) : Span (FastGram.check) 17664 17760) i lo hi
end TuranK4Minus.ShapeChecks7.B184
