import TuranK4Minus.FastGram
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B225
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five21600 : run (FastGram.check) 21600 4 = true := by decide +kernel
private theorem five21604 : run (FastGram.check) 21604 4 = true := by decide +kernel
private theorem five21608 : run (FastGram.check) 21608 4 = true := by decide +kernel
private theorem five21612 : run (FastGram.check) 21612 4 = true := by decide +kernel
private theorem five21616 : run (FastGram.check) 21616 4 = true := by decide +kernel
private theorem five21620 : run (FastGram.check) 21620 4 = true := by decide +kernel
private theorem five21624 : run (FastGram.check) 21624 4 = true := by decide +kernel
private theorem five21628 : run (FastGram.check) 21628 4 = true := by decide +kernel
private theorem five21632 : run (FastGram.check) 21632 4 = true := by decide +kernel
private theorem five21636 : run (FastGram.check) 21636 4 = true := by decide +kernel
private theorem five21640 : run (FastGram.check) 21640 4 = true := by decide +kernel
private theorem five21644 : run (FastGram.check) 21644 4 = true := by decide +kernel
private theorem five21648 : run (FastGram.check) 21648 4 = true := by decide +kernel
private theorem five21652 : run (FastGram.check) 21652 4 = true := by decide +kernel
private theorem five21656 : run (FastGram.check) 21656 4 = true := by decide +kernel
private theorem five21660 : run (FastGram.check) 21660 4 = true := by decide +kernel
private theorem five21664 : run (FastGram.check) 21664 4 = true := by decide +kernel
private theorem five21668 : run (FastGram.check) 21668 4 = true := by decide +kernel
private theorem five21672 : run (FastGram.check) 21672 4 = true := by decide +kernel
private theorem five21676 : run (FastGram.check) 21676 4 = true := by decide +kernel
private theorem five21680 : run (FastGram.check) 21680 4 = true := by decide +kernel
private theorem five21684 : run (FastGram.check) 21684 4 = true := by decide +kernel
private theorem five21688 : run (FastGram.check) 21688 4 = true := by decide +kernel
private theorem five21692 : run (FastGram.check) 21692 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 21600 21696 := by
  intro i lo hi
  rw [← FastGram.check_eq]
  exact ((join (join (join (join (sound five21600) (join (sound five21604) (sound five21608))) (join (sound five21612) (join (sound five21616) (sound five21620)))) (join (join (sound five21624) (join (sound five21628) (sound five21632))) (join (sound five21636) (join (sound five21640) (sound five21644))))) (join (join (join (sound five21648) (join (sound five21652) (sound five21656))) (join (sound five21660) (join (sound five21664) (sound five21668)))) (join (join (sound five21672) (join (sound five21676) (sound five21680))) (join (sound five21684) (join (sound five21688) (sound five21692)))))) : Span (FastGram.check) 21600 21696) i lo hi
end TuranK4Minus.ShapeChecks7.B225
