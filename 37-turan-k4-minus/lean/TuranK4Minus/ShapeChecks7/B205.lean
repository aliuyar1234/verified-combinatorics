import TuranK4Minus.FastGram
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B205
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five19680 : run (FastGram.check) 19680 4 = true := by decide +kernel
private theorem five19684 : run (FastGram.check) 19684 4 = true := by decide +kernel
private theorem five19688 : run (FastGram.check) 19688 4 = true := by decide +kernel
private theorem five19692 : run (FastGram.check) 19692 4 = true := by decide +kernel
private theorem five19696 : run (FastGram.check) 19696 4 = true := by decide +kernel
private theorem five19700 : run (FastGram.check) 19700 4 = true := by decide +kernel
private theorem five19704 : run (FastGram.check) 19704 4 = true := by decide +kernel
private theorem five19708 : run (FastGram.check) 19708 4 = true := by decide +kernel
private theorem five19712 : run (FastGram.check) 19712 4 = true := by decide +kernel
private theorem five19716 : run (FastGram.check) 19716 4 = true := by decide +kernel
private theorem five19720 : run (FastGram.check) 19720 4 = true := by decide +kernel
private theorem five19724 : run (FastGram.check) 19724 4 = true := by decide +kernel
private theorem five19728 : run (FastGram.check) 19728 4 = true := by decide +kernel
private theorem five19732 : run (FastGram.check) 19732 4 = true := by decide +kernel
private theorem five19736 : run (FastGram.check) 19736 4 = true := by decide +kernel
private theorem five19740 : run (FastGram.check) 19740 4 = true := by decide +kernel
private theorem five19744 : run (FastGram.check) 19744 4 = true := by decide +kernel
private theorem five19748 : run (FastGram.check) 19748 4 = true := by decide +kernel
private theorem five19752 : run (FastGram.check) 19752 4 = true := by decide +kernel
private theorem five19756 : run (FastGram.check) 19756 4 = true := by decide +kernel
private theorem five19760 : run (FastGram.check) 19760 4 = true := by decide +kernel
private theorem five19764 : run (FastGram.check) 19764 4 = true := by decide +kernel
private theorem five19768 : run (FastGram.check) 19768 4 = true := by decide +kernel
private theorem five19772 : run (FastGram.check) 19772 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 19680 19776 := by
  intro i lo hi
  rw [← FastGram.check_eq]
  exact ((join (join (join (join (sound five19680) (join (sound five19684) (sound five19688))) (join (sound five19692) (join (sound five19696) (sound five19700)))) (join (join (sound five19704) (join (sound five19708) (sound five19712))) (join (sound five19716) (join (sound five19720) (sound five19724))))) (join (join (join (sound five19728) (join (sound five19732) (sound five19736))) (join (sound five19740) (join (sound five19744) (sound five19748)))) (join (join (sound five19752) (join (sound five19756) (sound five19760))) (join (sound five19764) (join (sound five19768) (sound five19772)))))) : Span (FastGram.check) 19680 19776) i lo hi
end TuranK4Minus.ShapeChecks7.B205
