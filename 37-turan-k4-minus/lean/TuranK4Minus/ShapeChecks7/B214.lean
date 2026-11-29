import TuranK4Minus.FastGram
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B214
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five20544 : run (FastGram.check) 20544 4 = true := by decide +kernel
private theorem five20548 : run (FastGram.check) 20548 4 = true := by decide +kernel
private theorem five20552 : run (FastGram.check) 20552 4 = true := by decide +kernel
private theorem five20556 : run (FastGram.check) 20556 4 = true := by decide +kernel
private theorem five20560 : run (FastGram.check) 20560 4 = true := by decide +kernel
private theorem five20564 : run (FastGram.check) 20564 4 = true := by decide +kernel
private theorem five20568 : run (FastGram.check) 20568 4 = true := by decide +kernel
private theorem five20572 : run (FastGram.check) 20572 4 = true := by decide +kernel
private theorem five20576 : run (FastGram.check) 20576 4 = true := by decide +kernel
private theorem five20580 : run (FastGram.check) 20580 4 = true := by decide +kernel
private theorem five20584 : run (FastGram.check) 20584 4 = true := by decide +kernel
private theorem five20588 : run (FastGram.check) 20588 4 = true := by decide +kernel
private theorem five20592 : run (FastGram.check) 20592 4 = true := by decide +kernel
private theorem five20596 : run (FastGram.check) 20596 4 = true := by decide +kernel
private theorem five20600 : run (FastGram.check) 20600 4 = true := by decide +kernel
private theorem five20604 : run (FastGram.check) 20604 4 = true := by decide +kernel
private theorem five20608 : run (FastGram.check) 20608 4 = true := by decide +kernel
private theorem five20612 : run (FastGram.check) 20612 4 = true := by decide +kernel
private theorem five20616 : run (FastGram.check) 20616 4 = true := by decide +kernel
private theorem five20620 : run (FastGram.check) 20620 4 = true := by decide +kernel
private theorem five20624 : run (FastGram.check) 20624 4 = true := by decide +kernel
private theorem five20628 : run (FastGram.check) 20628 4 = true := by decide +kernel
private theorem five20632 : run (FastGram.check) 20632 4 = true := by decide +kernel
private theorem five20636 : run (FastGram.check) 20636 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 20544 20640 := by
  intro i lo hi
  rw [← FastGram.check_eq]
  exact ((join (join (join (join (sound five20544) (join (sound five20548) (sound five20552))) (join (sound five20556) (join (sound five20560) (sound five20564)))) (join (join (sound five20568) (join (sound five20572) (sound five20576))) (join (sound five20580) (join (sound five20584) (sound five20588))))) (join (join (join (sound five20592) (join (sound five20596) (sound five20600))) (join (sound five20604) (join (sound five20608) (sound five20612)))) (join (join (sound five20616) (join (sound five20620) (sound five20624))) (join (sound five20628) (join (sound five20632) (sound five20636)))))) : Span (FastGram.check) 20544 20640) i lo hi
end TuranK4Minus.ShapeChecks7.B214
