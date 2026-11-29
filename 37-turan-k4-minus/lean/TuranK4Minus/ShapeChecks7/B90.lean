import TuranK4Minus.FastFive
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B90
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five8640 : run (FastFive.check .five) 8640 4 = true := by decide +kernel
private theorem five8644 : run (FastFive.check .five) 8644 4 = true := by decide +kernel
private theorem five8648 : run (FastFive.check .five) 8648 4 = true := by decide +kernel
private theorem five8652 : run (FastFive.check .five) 8652 4 = true := by decide +kernel
private theorem five8656 : run (FastFive.check .five) 8656 4 = true := by decide +kernel
private theorem five8660 : run (FastFive.check .five) 8660 4 = true := by decide +kernel
private theorem five8664 : run (FastFive.check .five) 8664 4 = true := by decide +kernel
private theorem five8668 : run (FastFive.check .five) 8668 4 = true := by decide +kernel
private theorem five8672 : run (FastFive.check .five) 8672 4 = true := by decide +kernel
private theorem five8676 : run (FastFive.check .five) 8676 4 = true := by decide +kernel
private theorem five8680 : run (FastFive.check .five) 8680 4 = true := by decide +kernel
private theorem five8684 : run (FastFive.check .five) 8684 4 = true := by decide +kernel
private theorem five8688 : run (FastFive.check .five) 8688 4 = true := by decide +kernel
private theorem five8692 : run (FastFive.check .five) 8692 4 = true := by decide +kernel
private theorem five8696 : run (FastFive.check .five) 8696 4 = true := by decide +kernel
private theorem five8700 : run (FastFive.check .five) 8700 4 = true := by decide +kernel
private theorem five8704 : run (FastFive.check .five) 8704 4 = true := by decide +kernel
private theorem five8708 : run (FastFive.check .five) 8708 4 = true := by decide +kernel
private theorem five8712 : run (FastFive.check .five) 8712 4 = true := by decide +kernel
private theorem five8716 : run (FastFive.check .five) 8716 4 = true := by decide +kernel
private theorem five8720 : run (FastFive.check .five) 8720 4 = true := by decide +kernel
private theorem five8724 : run (FastFive.check .five) 8724 4 = true := by decide +kernel
private theorem five8728 : run (FastFive.check .five) 8728 4 = true := by decide +kernel
private theorem five8732 : run (FastFive.check .five) 8732 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 8640 8736 := by
  intro i lo hi
  rw [← FastFive.check_eq]
  exact ((join (join (join (join (sound five8640) (join (sound five8644) (sound five8648))) (join (sound five8652) (join (sound five8656) (sound five8660)))) (join (join (sound five8664) (join (sound five8668) (sound five8672))) (join (sound five8676) (join (sound five8680) (sound five8684))))) (join (join (join (sound five8688) (join (sound five8692) (sound five8696))) (join (sound five8700) (join (sound five8704) (sound five8708)))) (join (join (sound five8712) (join (sound five8716) (sound five8720))) (join (sound five8724) (join (sound five8728) (sound five8732)))))) : Span (FastFive.check .five) 8640 8736) i lo hi
end TuranK4Minus.ShapeChecks7.B90
