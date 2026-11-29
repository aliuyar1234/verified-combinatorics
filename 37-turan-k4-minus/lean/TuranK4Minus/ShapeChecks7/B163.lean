import TuranK4Minus.FastGram
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B163
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five15648 : run (FastGram.check) 15648 4 = true := by decide +kernel
private theorem five15652 : run (FastGram.check) 15652 4 = true := by decide +kernel
private theorem five15656 : run (FastGram.check) 15656 4 = true := by decide +kernel
private theorem five15660 : run (FastGram.check) 15660 4 = true := by decide +kernel
private theorem five15664 : run (FastGram.check) 15664 4 = true := by decide +kernel
private theorem five15668 : run (FastGram.check) 15668 4 = true := by decide +kernel
private theorem five15672 : run (FastGram.check) 15672 4 = true := by decide +kernel
private theorem five15676 : run (FastGram.check) 15676 4 = true := by decide +kernel
private theorem five15680 : run (FastGram.check) 15680 4 = true := by decide +kernel
private theorem five15684 : run (FastGram.check) 15684 4 = true := by decide +kernel
private theorem five15688 : run (FastGram.check) 15688 4 = true := by decide +kernel
private theorem five15692 : run (FastGram.check) 15692 4 = true := by decide +kernel
private theorem five15696 : run (FastGram.check) 15696 4 = true := by decide +kernel
private theorem five15700 : run (FastGram.check) 15700 4 = true := by decide +kernel
private theorem five15704 : run (FastGram.check) 15704 4 = true := by decide +kernel
private theorem five15708 : run (FastGram.check) 15708 4 = true := by decide +kernel
private theorem five15712 : run (FastGram.check) 15712 4 = true := by decide +kernel
private theorem five15716 : run (FastGram.check) 15716 4 = true := by decide +kernel
private theorem five15720 : run (FastGram.check) 15720 4 = true := by decide +kernel
private theorem five15724 : run (FastGram.check) 15724 4 = true := by decide +kernel
private theorem five15728 : run (FastGram.check) 15728 4 = true := by decide +kernel
private theorem five15732 : run (FastGram.check) 15732 4 = true := by decide +kernel
private theorem five15736 : run (FastGram.check) 15736 4 = true := by decide +kernel
private theorem five15740 : run (FastGram.check) 15740 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 15648 15744 := by
  intro i lo hi
  rw [← FastGram.check_eq]
  exact ((join (join (join (join (sound five15648) (join (sound five15652) (sound five15656))) (join (sound five15660) (join (sound five15664) (sound five15668)))) (join (join (sound five15672) (join (sound five15676) (sound five15680))) (join (sound five15684) (join (sound five15688) (sound five15692))))) (join (join (join (sound five15696) (join (sound five15700) (sound five15704))) (join (sound five15708) (join (sound five15712) (sound five15716)))) (join (join (sound five15720) (join (sound five15724) (sound five15728))) (join (sound five15732) (join (sound five15736) (sound five15740)))))) : Span (FastGram.check) 15648 15744) i lo hi
end TuranK4Minus.ShapeChecks7.B163
