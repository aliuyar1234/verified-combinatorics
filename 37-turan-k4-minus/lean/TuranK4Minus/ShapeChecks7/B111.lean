import TuranK4Minus.FastGram
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B111
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five10656 : run (FastGram.check) 10656 4 = true := by decide +kernel
private theorem five10660 : run (FastGram.check) 10660 4 = true := by decide +kernel
private theorem five10664 : run (FastGram.check) 10664 4 = true := by decide +kernel
private theorem five10668 : run (FastGram.check) 10668 4 = true := by decide +kernel
private theorem five10672 : run (FastGram.check) 10672 4 = true := by decide +kernel
private theorem five10676 : run (FastGram.check) 10676 4 = true := by decide +kernel
private theorem five10680 : run (FastGram.check) 10680 4 = true := by decide +kernel
private theorem five10684 : run (FastGram.check) 10684 4 = true := by decide +kernel
private theorem five10688 : run (FastGram.check) 10688 4 = true := by decide +kernel
private theorem five10692 : run (FastGram.check) 10692 4 = true := by decide +kernel
private theorem five10696 : run (FastGram.check) 10696 4 = true := by decide +kernel
private theorem five10700 : run (FastGram.check) 10700 4 = true := by decide +kernel
private theorem five10704 : run (FastGram.check) 10704 4 = true := by decide +kernel
private theorem five10708 : run (FastGram.check) 10708 4 = true := by decide +kernel
private theorem five10712 : run (FastGram.check) 10712 4 = true := by decide +kernel
private theorem five10716 : run (FastGram.check) 10716 4 = true := by decide +kernel
private theorem five10720 : run (FastGram.check) 10720 4 = true := by decide +kernel
private theorem five10724 : run (FastGram.check) 10724 4 = true := by decide +kernel
private theorem five10728 : run (FastGram.check) 10728 4 = true := by decide +kernel
private theorem five10732 : run (FastGram.check) 10732 4 = true := by decide +kernel
private theorem five10736 : run (FastGram.check) 10736 4 = true := by decide +kernel
private theorem five10740 : run (FastGram.check) 10740 4 = true := by decide +kernel
private theorem five10744 : run (FastGram.check) 10744 4 = true := by decide +kernel
private theorem five10748 : run (FastGram.check) 10748 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 10656 10752 := by
  intro i lo hi
  rw [← FastGram.check_eq]
  exact ((join (join (join (join (sound five10656) (join (sound five10660) (sound five10664))) (join (sound five10668) (join (sound five10672) (sound five10676)))) (join (join (sound five10680) (join (sound five10684) (sound five10688))) (join (sound five10692) (join (sound five10696) (sound five10700))))) (join (join (join (sound five10704) (join (sound five10708) (sound five10712))) (join (sound five10716) (join (sound five10720) (sound five10724)))) (join (join (sound five10728) (join (sound five10732) (sound five10736))) (join (sound five10740) (join (sound five10744) (sound five10748)))))) : Span (FastGram.check) 10656 10752) i lo hi
end TuranK4Minus.ShapeChecks7.B111
