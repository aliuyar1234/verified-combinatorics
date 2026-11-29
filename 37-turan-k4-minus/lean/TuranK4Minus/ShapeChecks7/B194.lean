import TuranK4Minus.FastGram
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B194
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five18624 : run (FastGram.check) 18624 4 = true := by decide +kernel
private theorem five18628 : run (FastGram.check) 18628 4 = true := by decide +kernel
private theorem five18632 : run (FastGram.check) 18632 4 = true := by decide +kernel
private theorem five18636 : run (FastGram.check) 18636 4 = true := by decide +kernel
private theorem five18640 : run (FastGram.check) 18640 4 = true := by decide +kernel
private theorem five18644 : run (FastGram.check) 18644 4 = true := by decide +kernel
private theorem five18648 : run (FastGram.check) 18648 4 = true := by decide +kernel
private theorem five18652 : run (FastGram.check) 18652 4 = true := by decide +kernel
private theorem five18656 : run (FastGram.check) 18656 4 = true := by decide +kernel
private theorem five18660 : run (FastGram.check) 18660 4 = true := by decide +kernel
private theorem five18664 : run (FastGram.check) 18664 4 = true := by decide +kernel
private theorem five18668 : run (FastGram.check) 18668 4 = true := by decide +kernel
private theorem five18672 : run (FastGram.check) 18672 4 = true := by decide +kernel
private theorem five18676 : run (FastGram.check) 18676 4 = true := by decide +kernel
private theorem five18680 : run (FastGram.check) 18680 4 = true := by decide +kernel
private theorem five18684 : run (FastGram.check) 18684 4 = true := by decide +kernel
private theorem five18688 : run (FastGram.check) 18688 4 = true := by decide +kernel
private theorem five18692 : run (FastGram.check) 18692 4 = true := by decide +kernel
private theorem five18696 : run (FastGram.check) 18696 4 = true := by decide +kernel
private theorem five18700 : run (FastGram.check) 18700 4 = true := by decide +kernel
private theorem five18704 : run (FastGram.check) 18704 4 = true := by decide +kernel
private theorem five18708 : run (FastGram.check) 18708 4 = true := by decide +kernel
private theorem five18712 : run (FastGram.check) 18712 4 = true := by decide +kernel
private theorem five18716 : run (FastGram.check) 18716 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 18624 18720 := by
  intro i lo hi
  rw [← FastGram.check_eq]
  exact ((join (join (join (join (sound five18624) (join (sound five18628) (sound five18632))) (join (sound five18636) (join (sound five18640) (sound five18644)))) (join (join (sound five18648) (join (sound five18652) (sound five18656))) (join (sound five18660) (join (sound five18664) (sound five18668))))) (join (join (join (sound five18672) (join (sound five18676) (sound five18680))) (join (sound five18684) (join (sound five18688) (sound five18692)))) (join (join (sound five18696) (join (sound five18700) (sound five18704))) (join (sound five18708) (join (sound five18712) (sound five18716)))))) : Span (FastGram.check) 18624 18720) i lo hi
end TuranK4Minus.ShapeChecks7.B194
