import TuranK4Minus.FastGram
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B141
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five13536 : run (FastGram.check) 13536 4 = true := by decide +kernel
private theorem five13540 : run (FastGram.check) 13540 4 = true := by decide +kernel
private theorem five13544 : run (FastGram.check) 13544 4 = true := by decide +kernel
private theorem five13548 : run (FastGram.check) 13548 4 = true := by decide +kernel
private theorem five13552 : run (FastGram.check) 13552 4 = true := by decide +kernel
private theorem five13556 : run (FastGram.check) 13556 4 = true := by decide +kernel
private theorem five13560 : run (FastGram.check) 13560 4 = true := by decide +kernel
private theorem five13564 : run (FastGram.check) 13564 4 = true := by decide +kernel
private theorem five13568 : run (FastGram.check) 13568 4 = true := by decide +kernel
private theorem five13572 : run (FastGram.check) 13572 4 = true := by decide +kernel
private theorem five13576 : run (FastGram.check) 13576 4 = true := by decide +kernel
private theorem five13580 : run (FastGram.check) 13580 4 = true := by decide +kernel
private theorem five13584 : run (FastGram.check) 13584 4 = true := by decide +kernel
private theorem five13588 : run (FastGram.check) 13588 4 = true := by decide +kernel
private theorem five13592 : run (FastGram.check) 13592 4 = true := by decide +kernel
private theorem five13596 : run (FastGram.check) 13596 4 = true := by decide +kernel
private theorem five13600 : run (FastGram.check) 13600 4 = true := by decide +kernel
private theorem five13604 : run (FastGram.check) 13604 4 = true := by decide +kernel
private theorem five13608 : run (FastGram.check) 13608 4 = true := by decide +kernel
private theorem five13612 : run (FastGram.check) 13612 4 = true := by decide +kernel
private theorem five13616 : run (FastGram.check) 13616 4 = true := by decide +kernel
private theorem five13620 : run (FastGram.check) 13620 4 = true := by decide +kernel
private theorem five13624 : run (FastGram.check) 13624 4 = true := by decide +kernel
private theorem five13628 : run (FastGram.check) 13628 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 13536 13632 := by
  intro i lo hi
  rw [← FastGram.check_eq]
  exact ((join (join (join (join (sound five13536) (join (sound five13540) (sound five13544))) (join (sound five13548) (join (sound five13552) (sound five13556)))) (join (join (sound five13560) (join (sound five13564) (sound five13568))) (join (sound five13572) (join (sound five13576) (sound five13580))))) (join (join (join (sound five13584) (join (sound five13588) (sound five13592))) (join (sound five13596) (join (sound five13600) (sound five13604)))) (join (join (sound five13608) (join (sound five13612) (sound five13616))) (join (sound five13620) (join (sound five13624) (sound five13628)))))) : Span (FastGram.check) 13536 13632) i lo hi
end TuranK4Minus.ShapeChecks7.B141
