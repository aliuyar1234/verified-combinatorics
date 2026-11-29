import TuranK4Minus.FastFive
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B70
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five6720 : run (FastFive.check .five) 6720 4 = true := by decide +kernel
private theorem five6724 : run (FastFive.check .five) 6724 4 = true := by decide +kernel
private theorem five6728 : run (FastFive.check .five) 6728 4 = true := by decide +kernel
private theorem five6732 : run (FastFive.check .five) 6732 4 = true := by decide +kernel
private theorem five6736 : run (FastFive.check .five) 6736 4 = true := by decide +kernel
private theorem five6740 : run (FastFive.check .five) 6740 4 = true := by decide +kernel
private theorem five6744 : run (FastFive.check .five) 6744 4 = true := by decide +kernel
private theorem five6748 : run (FastFive.check .five) 6748 4 = true := by decide +kernel
private theorem five6752 : run (FastFive.check .five) 6752 4 = true := by decide +kernel
private theorem five6756 : run (FastFive.check .five) 6756 4 = true := by decide +kernel
private theorem five6760 : run (FastFive.check .five) 6760 4 = true := by decide +kernel
private theorem five6764 : run (FastFive.check .five) 6764 4 = true := by decide +kernel
private theorem five6768 : run (FastFive.check .five) 6768 4 = true := by decide +kernel
private theorem five6772 : run (FastFive.check .five) 6772 4 = true := by decide +kernel
private theorem five6776 : run (FastFive.check .five) 6776 4 = true := by decide +kernel
private theorem five6780 : run (FastFive.check .five) 6780 4 = true := by decide +kernel
private theorem five6784 : run (FastFive.check .five) 6784 4 = true := by decide +kernel
private theorem five6788 : run (FastFive.check .five) 6788 4 = true := by decide +kernel
private theorem five6792 : run (FastFive.check .five) 6792 4 = true := by decide +kernel
private theorem five6796 : run (FastFive.check .five) 6796 4 = true := by decide +kernel
private theorem five6800 : run (FastFive.check .five) 6800 4 = true := by decide +kernel
private theorem five6804 : run (FastFive.check .five) 6804 4 = true := by decide +kernel
private theorem five6808 : run (FastFive.check .five) 6808 4 = true := by decide +kernel
private theorem five6812 : run (FastFive.check .five) 6812 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 6720 6816 := by
  intro i lo hi
  rw [← FastFive.check_eq]
  exact ((join (join (join (join (sound five6720) (join (sound five6724) (sound five6728))) (join (sound five6732) (join (sound five6736) (sound five6740)))) (join (join (sound five6744) (join (sound five6748) (sound five6752))) (join (sound five6756) (join (sound five6760) (sound five6764))))) (join (join (join (sound five6768) (join (sound five6772) (sound five6776))) (join (sound five6780) (join (sound five6784) (sound five6788)))) (join (join (sound five6792) (join (sound five6796) (sound five6800))) (join (sound five6804) (join (sound five6808) (sound five6812)))))) : Span (FastFive.check .five) 6720 6816) i lo hi
end TuranK4Minus.ShapeChecks7.B70
