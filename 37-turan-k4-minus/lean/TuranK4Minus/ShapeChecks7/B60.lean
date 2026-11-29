import TuranK4Minus.FastFive
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B60
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five5760 : run (FastFive.check .five) 5760 4 = true := by decide +kernel
private theorem five5764 : run (FastFive.check .five) 5764 4 = true := by decide +kernel
private theorem five5768 : run (FastFive.check .five) 5768 4 = true := by decide +kernel
private theorem five5772 : run (FastFive.check .five) 5772 4 = true := by decide +kernel
private theorem five5776 : run (FastFive.check .five) 5776 4 = true := by decide +kernel
private theorem five5780 : run (FastFive.check .five) 5780 4 = true := by decide +kernel
private theorem five5784 : run (FastFive.check .five) 5784 4 = true := by decide +kernel
private theorem five5788 : run (FastFive.check .five) 5788 4 = true := by decide +kernel
private theorem five5792 : run (FastFive.check .five) 5792 4 = true := by decide +kernel
private theorem five5796 : run (FastFive.check .five) 5796 4 = true := by decide +kernel
private theorem five5800 : run (FastFive.check .five) 5800 4 = true := by decide +kernel
private theorem five5804 : run (FastFive.check .five) 5804 4 = true := by decide +kernel
private theorem five5808 : run (FastFive.check .five) 5808 4 = true := by decide +kernel
private theorem five5812 : run (FastFive.check .five) 5812 4 = true := by decide +kernel
private theorem five5816 : run (FastFive.check .five) 5816 4 = true := by decide +kernel
private theorem five5820 : run (FastFive.check .five) 5820 4 = true := by decide +kernel
private theorem five5824 : run (FastFive.check .five) 5824 4 = true := by decide +kernel
private theorem five5828 : run (FastFive.check .five) 5828 4 = true := by decide +kernel
private theorem five5832 : run (FastFive.check .five) 5832 4 = true := by decide +kernel
private theorem five5836 : run (FastFive.check .five) 5836 4 = true := by decide +kernel
private theorem five5840 : run (FastFive.check .five) 5840 4 = true := by decide +kernel
private theorem five5844 : run (FastFive.check .five) 5844 4 = true := by decide +kernel
private theorem five5848 : run (FastFive.check .five) 5848 4 = true := by decide +kernel
private theorem five5852 : run (FastFive.check .five) 5852 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 5760 5856 := by
  intro i lo hi
  rw [← FastFive.check_eq]
  exact ((join (join (join (join (sound five5760) (join (sound five5764) (sound five5768))) (join (sound five5772) (join (sound five5776) (sound five5780)))) (join (join (sound five5784) (join (sound five5788) (sound five5792))) (join (sound five5796) (join (sound five5800) (sound five5804))))) (join (join (join (sound five5808) (join (sound five5812) (sound five5816))) (join (sound five5820) (join (sound five5824) (sound five5828)))) (join (join (sound five5832) (join (sound five5836) (sound five5840))) (join (sound five5844) (join (sound five5848) (sound five5852)))))) : Span (FastFive.check .five) 5760 5856) i lo hi
end TuranK4Minus.ShapeChecks7.B60
