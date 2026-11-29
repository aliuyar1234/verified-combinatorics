import TuranK4Minus.FastGram
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B193
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five18528 : run (FastGram.check) 18528 4 = true := by decide +kernel
private theorem five18532 : run (FastGram.check) 18532 4 = true := by decide +kernel
private theorem five18536 : run (FastGram.check) 18536 4 = true := by decide +kernel
private theorem five18540 : run (FastGram.check) 18540 4 = true := by decide +kernel
private theorem five18544 : run (FastGram.check) 18544 4 = true := by decide +kernel
private theorem five18548 : run (FastGram.check) 18548 4 = true := by decide +kernel
private theorem five18552 : run (FastGram.check) 18552 4 = true := by decide +kernel
private theorem five18556 : run (FastGram.check) 18556 4 = true := by decide +kernel
private theorem five18560 : run (FastGram.check) 18560 4 = true := by decide +kernel
private theorem five18564 : run (FastGram.check) 18564 4 = true := by decide +kernel
private theorem five18568 : run (FastGram.check) 18568 4 = true := by decide +kernel
private theorem five18572 : run (FastGram.check) 18572 4 = true := by decide +kernel
private theorem five18576 : run (FastGram.check) 18576 4 = true := by decide +kernel
private theorem five18580 : run (FastGram.check) 18580 4 = true := by decide +kernel
private theorem five18584 : run (FastGram.check) 18584 4 = true := by decide +kernel
private theorem five18588 : run (FastGram.check) 18588 4 = true := by decide +kernel
private theorem five18592 : run (FastGram.check) 18592 4 = true := by decide +kernel
private theorem five18596 : run (FastGram.check) 18596 4 = true := by decide +kernel
private theorem five18600 : run (FastGram.check) 18600 4 = true := by decide +kernel
private theorem five18604 : run (FastGram.check) 18604 4 = true := by decide +kernel
private theorem five18608 : run (FastGram.check) 18608 4 = true := by decide +kernel
private theorem five18612 : run (FastGram.check) 18612 4 = true := by decide +kernel
private theorem five18616 : run (FastGram.check) 18616 4 = true := by decide +kernel
private theorem five18620 : run (FastGram.check) 18620 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 18528 18624 := by
  intro i lo hi
  rw [← FastGram.check_eq]
  exact ((join (join (join (join (sound five18528) (join (sound five18532) (sound five18536))) (join (sound five18540) (join (sound five18544) (sound five18548)))) (join (join (sound five18552) (join (sound five18556) (sound five18560))) (join (sound five18564) (join (sound five18568) (sound five18572))))) (join (join (join (sound five18576) (join (sound five18580) (sound five18584))) (join (sound five18588) (join (sound five18592) (sound five18596)))) (join (join (sound five18600) (join (sound five18604) (sound five18608))) (join (sound five18612) (join (sound five18616) (sound five18620)))))) : Span (FastGram.check) 18528 18624) i lo hi
end TuranK4Minus.ShapeChecks7.B193
