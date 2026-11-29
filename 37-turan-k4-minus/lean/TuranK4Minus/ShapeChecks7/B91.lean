import TuranK4Minus.FastFive
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B91
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five8736 : run (FastFive.check .five) 8736 4 = true := by decide +kernel
private theorem five8740 : run (FastFive.check .five) 8740 4 = true := by decide +kernel
private theorem five8744 : run (FastFive.check .five) 8744 4 = true := by decide +kernel
private theorem five8748 : run (FastFive.check .five) 8748 4 = true := by decide +kernel
private theorem five8752 : run (FastFive.check .five) 8752 4 = true := by decide +kernel
private theorem five8756 : run (FastFive.check .five) 8756 4 = true := by decide +kernel
private theorem five8760 : run (FastFive.check .five) 8760 4 = true := by decide +kernel
private theorem five8764 : run (FastFive.check .five) 8764 4 = true := by decide +kernel
private theorem five8768 : run (FastFive.check .five) 8768 4 = true := by decide +kernel
private theorem five8772 : run (FastFive.check .five) 8772 4 = true := by decide +kernel
private theorem five8776 : run (FastFive.check .five) 8776 4 = true := by decide +kernel
private theorem five8780 : run (FastFive.check .five) 8780 4 = true := by decide +kernel
private theorem five8784 : run (FastFive.check .five) 8784 4 = true := by decide +kernel
private theorem five8788 : run (FastFive.check .five) 8788 4 = true := by decide +kernel
private theorem five8792 : run (FastFive.check .five) 8792 4 = true := by decide +kernel
private theorem five8796 : run (FastFive.check .five) 8796 4 = true := by decide +kernel
private theorem five8800 : run (FastFive.check .five) 8800 4 = true := by decide +kernel
private theorem five8804 : run (FastFive.check .five) 8804 4 = true := by decide +kernel
private theorem five8808 : run (FastFive.check .five) 8808 4 = true := by decide +kernel
private theorem five8812 : run (FastFive.check .five) 8812 4 = true := by decide +kernel
private theorem five8816 : run (FastFive.check .five) 8816 4 = true := by decide +kernel
private theorem five8820 : run (FastFive.check .five) 8820 4 = true := by decide +kernel
private theorem five8824 : run (FastFive.check .five) 8824 4 = true := by decide +kernel
private theorem five8828 : run (FastFive.check .five) 8828 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 8736 8832 := by
  intro i lo hi
  rw [← FastFive.check_eq]
  exact ((join (join (join (join (sound five8736) (join (sound five8740) (sound five8744))) (join (sound five8748) (join (sound five8752) (sound five8756)))) (join (join (sound five8760) (join (sound five8764) (sound five8768))) (join (sound five8772) (join (sound five8776) (sound five8780))))) (join (join (join (sound five8784) (join (sound five8788) (sound five8792))) (join (sound five8796) (join (sound five8800) (sound five8804)))) (join (join (sound five8808) (join (sound five8812) (sound five8816))) (join (sound five8820) (join (sound five8824) (sound five8828)))))) : Span (FastFive.check .five) 8736 8832) i lo hi
end TuranK4Minus.ShapeChecks7.B91
