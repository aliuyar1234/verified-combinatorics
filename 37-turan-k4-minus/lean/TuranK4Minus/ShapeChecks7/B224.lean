import TuranK4Minus.FastGram
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B224
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five21504 : run (FastGram.check) 21504 4 = true := by decide +kernel
private theorem five21508 : run (FastGram.check) 21508 4 = true := by decide +kernel
private theorem five21512 : run (FastGram.check) 21512 4 = true := by decide +kernel
private theorem five21516 : run (FastGram.check) 21516 4 = true := by decide +kernel
private theorem five21520 : run (FastGram.check) 21520 4 = true := by decide +kernel
private theorem five21524 : run (FastGram.check) 21524 4 = true := by decide +kernel
private theorem five21528 : run (FastGram.check) 21528 4 = true := by decide +kernel
private theorem five21532 : run (FastGram.check) 21532 4 = true := by decide +kernel
private theorem five21536 : run (FastGram.check) 21536 4 = true := by decide +kernel
private theorem five21540 : run (FastGram.check) 21540 4 = true := by decide +kernel
private theorem five21544 : run (FastGram.check) 21544 4 = true := by decide +kernel
private theorem five21548 : run (FastGram.check) 21548 4 = true := by decide +kernel
private theorem five21552 : run (FastGram.check) 21552 4 = true := by decide +kernel
private theorem five21556 : run (FastGram.check) 21556 4 = true := by decide +kernel
private theorem five21560 : run (FastGram.check) 21560 4 = true := by decide +kernel
private theorem five21564 : run (FastGram.check) 21564 4 = true := by decide +kernel
private theorem five21568 : run (FastGram.check) 21568 4 = true := by decide +kernel
private theorem five21572 : run (FastGram.check) 21572 4 = true := by decide +kernel
private theorem five21576 : run (FastGram.check) 21576 4 = true := by decide +kernel
private theorem five21580 : run (FastGram.check) 21580 4 = true := by decide +kernel
private theorem five21584 : run (FastGram.check) 21584 4 = true := by decide +kernel
private theorem five21588 : run (FastGram.check) 21588 4 = true := by decide +kernel
private theorem five21592 : run (FastGram.check) 21592 4 = true := by decide +kernel
private theorem five21596 : run (FastGram.check) 21596 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 21504 21600 := by
  intro i lo hi
  rw [← FastGram.check_eq]
  exact ((join (join (join (join (sound five21504) (join (sound five21508) (sound five21512))) (join (sound five21516) (join (sound five21520) (sound five21524)))) (join (join (sound five21528) (join (sound five21532) (sound five21536))) (join (sound five21540) (join (sound five21544) (sound five21548))))) (join (join (join (sound five21552) (join (sound five21556) (sound five21560))) (join (sound five21564) (join (sound five21568) (sound five21572)))) (join (join (sound five21576) (join (sound five21580) (sound five21584))) (join (sound five21588) (join (sound five21592) (sound five21596)))))) : Span (FastGram.check) 21504 21600) i lo hi
end TuranK4Minus.ShapeChecks7.B224
