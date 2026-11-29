import TuranK4Minus.FastGram
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B121
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five11616 : run (FastGram.check) 11616 4 = true := by decide +kernel
private theorem five11620 : run (FastGram.check) 11620 4 = true := by decide +kernel
private theorem five11624 : run (FastGram.check) 11624 4 = true := by decide +kernel
private theorem five11628 : run (FastGram.check) 11628 4 = true := by decide +kernel
private theorem five11632 : run (FastGram.check) 11632 4 = true := by decide +kernel
private theorem five11636 : run (FastGram.check) 11636 4 = true := by decide +kernel
private theorem five11640 : run (FastGram.check) 11640 4 = true := by decide +kernel
private theorem five11644 : run (FastGram.check) 11644 4 = true := by decide +kernel
private theorem five11648 : run (FastGram.check) 11648 4 = true := by decide +kernel
private theorem five11652 : run (FastGram.check) 11652 4 = true := by decide +kernel
private theorem five11656 : run (FastGram.check) 11656 4 = true := by decide +kernel
private theorem five11660 : run (FastGram.check) 11660 4 = true := by decide +kernel
private theorem five11664 : run (FastGram.check) 11664 4 = true := by decide +kernel
private theorem five11668 : run (FastGram.check) 11668 4 = true := by decide +kernel
private theorem five11672 : run (FastGram.check) 11672 4 = true := by decide +kernel
private theorem five11676 : run (FastGram.check) 11676 4 = true := by decide +kernel
private theorem five11680 : run (FastGram.check) 11680 4 = true := by decide +kernel
private theorem five11684 : run (FastGram.check) 11684 4 = true := by decide +kernel
private theorem five11688 : run (FastGram.check) 11688 4 = true := by decide +kernel
private theorem five11692 : run (FastGram.check) 11692 4 = true := by decide +kernel
private theorem five11696 : run (FastGram.check) 11696 4 = true := by decide +kernel
private theorem five11700 : run (FastGram.check) 11700 4 = true := by decide +kernel
private theorem five11704 : run (FastGram.check) 11704 4 = true := by decide +kernel
private theorem five11708 : run (FastGram.check) 11708 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 11616 11712 := by
  intro i lo hi
  rw [← FastGram.check_eq]
  exact ((join (join (join (join (sound five11616) (join (sound five11620) (sound five11624))) (join (sound five11628) (join (sound five11632) (sound five11636)))) (join (join (sound five11640) (join (sound five11644) (sound five11648))) (join (sound five11652) (join (sound five11656) (sound five11660))))) (join (join (join (sound five11664) (join (sound five11668) (sound five11672))) (join (sound five11676) (join (sound five11680) (sound five11684)))) (join (join (sound five11688) (join (sound five11692) (sound five11696))) (join (sound five11700) (join (sound five11704) (sound five11708)))))) : Span (FastGram.check) 11616 11712) i lo hi
end TuranK4Minus.ShapeChecks7.B121
