import TuranK4Minus.FastGram
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B132
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five12672 : run (FastGram.check) 12672 4 = true := by decide +kernel
private theorem five12676 : run (FastGram.check) 12676 4 = true := by decide +kernel
private theorem five12680 : run (FastGram.check) 12680 4 = true := by decide +kernel
private theorem five12684 : run (FastGram.check) 12684 4 = true := by decide +kernel
private theorem five12688 : run (FastGram.check) 12688 4 = true := by decide +kernel
private theorem five12692 : run (FastGram.check) 12692 4 = true := by decide +kernel
private theorem five12696 : run (FastGram.check) 12696 4 = true := by decide +kernel
private theorem five12700 : run (FastGram.check) 12700 4 = true := by decide +kernel
private theorem five12704 : run (FastGram.check) 12704 4 = true := by decide +kernel
private theorem five12708 : run (FastGram.check) 12708 4 = true := by decide +kernel
private theorem five12712 : run (FastGram.check) 12712 4 = true := by decide +kernel
private theorem five12716 : run (FastGram.check) 12716 4 = true := by decide +kernel
private theorem five12720 : run (FastGram.check) 12720 4 = true := by decide +kernel
private theorem five12724 : run (FastGram.check) 12724 4 = true := by decide +kernel
private theorem five12728 : run (FastGram.check) 12728 4 = true := by decide +kernel
private theorem five12732 : run (FastGram.check) 12732 4 = true := by decide +kernel
private theorem five12736 : run (FastGram.check) 12736 4 = true := by decide +kernel
private theorem five12740 : run (FastGram.check) 12740 4 = true := by decide +kernel
private theorem five12744 : run (FastGram.check) 12744 4 = true := by decide +kernel
private theorem five12748 : run (FastGram.check) 12748 4 = true := by decide +kernel
private theorem five12752 : run (FastGram.check) 12752 4 = true := by decide +kernel
private theorem five12756 : run (FastGram.check) 12756 4 = true := by decide +kernel
private theorem five12760 : run (FastGram.check) 12760 4 = true := by decide +kernel
private theorem five12764 : run (FastGram.check) 12764 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 12672 12768 := by
  intro i lo hi
  rw [← FastGram.check_eq]
  exact ((join (join (join (join (sound five12672) (join (sound five12676) (sound five12680))) (join (sound five12684) (join (sound five12688) (sound five12692)))) (join (join (sound five12696) (join (sound five12700) (sound five12704))) (join (sound five12708) (join (sound five12712) (sound five12716))))) (join (join (join (sound five12720) (join (sound five12724) (sound five12728))) (join (sound five12732) (join (sound five12736) (sound five12740)))) (join (join (sound five12744) (join (sound five12748) (sound five12752))) (join (sound five12756) (join (sound five12760) (sound five12764)))))) : Span (FastGram.check) 12672 12768) i lo hi
end TuranK4Minus.ShapeChecks7.B132
