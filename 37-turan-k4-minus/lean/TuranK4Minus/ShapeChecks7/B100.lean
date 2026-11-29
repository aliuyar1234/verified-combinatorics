import TuranK4Minus.FastGram
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B100
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five9600 : run (FastGram.check) 9600 4 = true := by decide +kernel
private theorem five9604 : run (FastGram.check) 9604 4 = true := by decide +kernel
private theorem five9608 : run (FastGram.check) 9608 4 = true := by decide +kernel
private theorem five9612 : run (FastGram.check) 9612 4 = true := by decide +kernel
private theorem five9616 : run (FastGram.check) 9616 4 = true := by decide +kernel
private theorem five9620 : run (FastGram.check) 9620 4 = true := by decide +kernel
private theorem five9624 : run (FastGram.check) 9624 4 = true := by decide +kernel
private theorem five9628 : run (FastGram.check) 9628 4 = true := by decide +kernel
private theorem five9632 : run (FastGram.check) 9632 4 = true := by decide +kernel
private theorem five9636 : run (FastGram.check) 9636 4 = true := by decide +kernel
private theorem five9640 : run (FastGram.check) 9640 4 = true := by decide +kernel
private theorem five9644 : run (FastGram.check) 9644 4 = true := by decide +kernel
private theorem five9648 : run (FastGram.check) 9648 4 = true := by decide +kernel
private theorem five9652 : run (FastGram.check) 9652 4 = true := by decide +kernel
private theorem five9656 : run (FastGram.check) 9656 4 = true := by decide +kernel
private theorem five9660 : run (FastGram.check) 9660 4 = true := by decide +kernel
private theorem five9664 : run (FastGram.check) 9664 4 = true := by decide +kernel
private theorem five9668 : run (FastGram.check) 9668 4 = true := by decide +kernel
private theorem five9672 : run (FastGram.check) 9672 4 = true := by decide +kernel
private theorem five9676 : run (FastGram.check) 9676 4 = true := by decide +kernel
private theorem five9680 : run (FastGram.check) 9680 4 = true := by decide +kernel
private theorem five9684 : run (FastGram.check) 9684 4 = true := by decide +kernel
private theorem five9688 : run (FastGram.check) 9688 4 = true := by decide +kernel
private theorem five9692 : run (FastGram.check) 9692 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 9600 9696 := by
  intro i lo hi
  rw [← FastGram.check_eq]
  exact ((join (join (join (join (sound five9600) (join (sound five9604) (sound five9608))) (join (sound five9612) (join (sound five9616) (sound five9620)))) (join (join (sound five9624) (join (sound five9628) (sound five9632))) (join (sound five9636) (join (sound five9640) (sound five9644))))) (join (join (join (sound five9648) (join (sound five9652) (sound five9656))) (join (sound five9660) (join (sound five9664) (sound five9668)))) (join (join (sound five9672) (join (sound five9676) (sound five9680))) (join (sound five9684) (join (sound five9688) (sound five9692)))))) : Span (FastGram.check) 9600 9696) i lo hi
end TuranK4Minus.ShapeChecks7.B100
