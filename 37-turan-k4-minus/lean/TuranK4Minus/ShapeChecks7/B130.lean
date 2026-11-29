import TuranK4Minus.FastGram
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B130
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five12480 : run (FastGram.check) 12480 4 = true := by decide +kernel
private theorem five12484 : run (FastGram.check) 12484 4 = true := by decide +kernel
private theorem five12488 : run (FastGram.check) 12488 4 = true := by decide +kernel
private theorem five12492 : run (FastGram.check) 12492 4 = true := by decide +kernel
private theorem five12496 : run (FastGram.check) 12496 4 = true := by decide +kernel
private theorem five12500 : run (FastGram.check) 12500 4 = true := by decide +kernel
private theorem five12504 : run (FastGram.check) 12504 4 = true := by decide +kernel
private theorem five12508 : run (FastGram.check) 12508 4 = true := by decide +kernel
private theorem five12512 : run (FastGram.check) 12512 4 = true := by decide +kernel
private theorem five12516 : run (FastGram.check) 12516 4 = true := by decide +kernel
private theorem five12520 : run (FastGram.check) 12520 4 = true := by decide +kernel
private theorem five12524 : run (FastGram.check) 12524 4 = true := by decide +kernel
private theorem five12528 : run (FastGram.check) 12528 4 = true := by decide +kernel
private theorem five12532 : run (FastGram.check) 12532 4 = true := by decide +kernel
private theorem five12536 : run (FastGram.check) 12536 4 = true := by decide +kernel
private theorem five12540 : run (FastGram.check) 12540 4 = true := by decide +kernel
private theorem five12544 : run (FastGram.check) 12544 4 = true := by decide +kernel
private theorem five12548 : run (FastGram.check) 12548 4 = true := by decide +kernel
private theorem five12552 : run (FastGram.check) 12552 4 = true := by decide +kernel
private theorem five12556 : run (FastGram.check) 12556 4 = true := by decide +kernel
private theorem five12560 : run (FastGram.check) 12560 4 = true := by decide +kernel
private theorem five12564 : run (FastGram.check) 12564 4 = true := by decide +kernel
private theorem five12568 : run (FastGram.check) 12568 4 = true := by decide +kernel
private theorem five12572 : run (FastGram.check) 12572 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 12480 12576 := by
  intro i lo hi
  rw [← FastGram.check_eq]
  exact ((join (join (join (join (sound five12480) (join (sound five12484) (sound five12488))) (join (sound five12492) (join (sound five12496) (sound five12500)))) (join (join (sound five12504) (join (sound five12508) (sound five12512))) (join (sound five12516) (join (sound five12520) (sound five12524))))) (join (join (join (sound five12528) (join (sound five12532) (sound five12536))) (join (sound five12540) (join (sound five12544) (sound five12548)))) (join (join (sound five12552) (join (sound five12556) (sound five12560))) (join (sound five12564) (join (sound five12568) (sound five12572)))))) : Span (FastGram.check) 12480 12576) i lo hi
end TuranK4Minus.ShapeChecks7.B130
