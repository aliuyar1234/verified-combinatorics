import TuranK4Minus.FastGram
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B142
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five13632 : run (FastGram.check) 13632 4 = true := by decide +kernel
private theorem five13636 : run (FastGram.check) 13636 4 = true := by decide +kernel
private theorem five13640 : run (FastGram.check) 13640 4 = true := by decide +kernel
private theorem five13644 : run (FastGram.check) 13644 4 = true := by decide +kernel
private theorem five13648 : run (FastGram.check) 13648 4 = true := by decide +kernel
private theorem five13652 : run (FastGram.check) 13652 4 = true := by decide +kernel
private theorem five13656 : run (FastGram.check) 13656 4 = true := by decide +kernel
private theorem five13660 : run (FastGram.check) 13660 4 = true := by decide +kernel
private theorem five13664 : run (FastGram.check) 13664 4 = true := by decide +kernel
private theorem five13668 : run (FastGram.check) 13668 4 = true := by decide +kernel
private theorem five13672 : run (FastGram.check) 13672 4 = true := by decide +kernel
private theorem five13676 : run (FastGram.check) 13676 4 = true := by decide +kernel
private theorem five13680 : run (FastGram.check) 13680 4 = true := by decide +kernel
private theorem five13684 : run (FastGram.check) 13684 4 = true := by decide +kernel
private theorem five13688 : run (FastGram.check) 13688 4 = true := by decide +kernel
private theorem five13692 : run (FastGram.check) 13692 4 = true := by decide +kernel
private theorem five13696 : run (FastGram.check) 13696 4 = true := by decide +kernel
private theorem five13700 : run (FastGram.check) 13700 4 = true := by decide +kernel
private theorem five13704 : run (FastGram.check) 13704 4 = true := by decide +kernel
private theorem five13708 : run (FastGram.check) 13708 4 = true := by decide +kernel
private theorem five13712 : run (FastGram.check) 13712 4 = true := by decide +kernel
private theorem five13716 : run (FastGram.check) 13716 4 = true := by decide +kernel
private theorem five13720 : run (FastGram.check) 13720 4 = true := by decide +kernel
private theorem five13724 : run (FastGram.check) 13724 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 13632 13728 := by
  intro i lo hi
  rw [← FastGram.check_eq]
  exact ((join (join (join (join (sound five13632) (join (sound five13636) (sound five13640))) (join (sound five13644) (join (sound five13648) (sound five13652)))) (join (join (sound five13656) (join (sound five13660) (sound five13664))) (join (sound five13668) (join (sound five13672) (sound five13676))))) (join (join (join (sound five13680) (join (sound five13684) (sound five13688))) (join (sound five13692) (join (sound five13696) (sound five13700)))) (join (join (sound five13704) (join (sound five13708) (sound five13712))) (join (sound five13716) (join (sound five13720) (sound five13724)))))) : Span (FastGram.check) 13632 13728) i lo hi
end TuranK4Minus.ShapeChecks7.B142
