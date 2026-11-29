import TuranK4Minus.FastGram
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B215
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five20640 : run (FastGram.check) 20640 4 = true := by decide +kernel
private theorem five20644 : run (FastGram.check) 20644 4 = true := by decide +kernel
private theorem five20648 : run (FastGram.check) 20648 4 = true := by decide +kernel
private theorem five20652 : run (FastGram.check) 20652 4 = true := by decide +kernel
private theorem five20656 : run (FastGram.check) 20656 4 = true := by decide +kernel
private theorem five20660 : run (FastGram.check) 20660 4 = true := by decide +kernel
private theorem five20664 : run (FastGram.check) 20664 4 = true := by decide +kernel
private theorem five20668 : run (FastGram.check) 20668 4 = true := by decide +kernel
private theorem five20672 : run (FastGram.check) 20672 4 = true := by decide +kernel
private theorem five20676 : run (FastGram.check) 20676 4 = true := by decide +kernel
private theorem five20680 : run (FastGram.check) 20680 4 = true := by decide +kernel
private theorem five20684 : run (FastGram.check) 20684 4 = true := by decide +kernel
private theorem five20688 : run (FastGram.check) 20688 4 = true := by decide +kernel
private theorem five20692 : run (FastGram.check) 20692 4 = true := by decide +kernel
private theorem five20696 : run (FastGram.check) 20696 4 = true := by decide +kernel
private theorem five20700 : run (FastGram.check) 20700 4 = true := by decide +kernel
private theorem five20704 : run (FastGram.check) 20704 4 = true := by decide +kernel
private theorem five20708 : run (FastGram.check) 20708 4 = true := by decide +kernel
private theorem five20712 : run (FastGram.check) 20712 4 = true := by decide +kernel
private theorem five20716 : run (FastGram.check) 20716 4 = true := by decide +kernel
private theorem five20720 : run (FastGram.check) 20720 4 = true := by decide +kernel
private theorem five20724 : run (FastGram.check) 20724 4 = true := by decide +kernel
private theorem five20728 : run (FastGram.check) 20728 4 = true := by decide +kernel
private theorem five20732 : run (FastGram.check) 20732 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 20640 20736 := by
  intro i lo hi
  rw [← FastGram.check_eq]
  exact ((join (join (join (join (sound five20640) (join (sound five20644) (sound five20648))) (join (sound five20652) (join (sound five20656) (sound five20660)))) (join (join (sound five20664) (join (sound five20668) (sound five20672))) (join (sound five20676) (join (sound five20680) (sound five20684))))) (join (join (join (sound five20688) (join (sound five20692) (sound five20696))) (join (sound five20700) (join (sound five20704) (sound five20708)))) (join (join (sound five20712) (join (sound five20716) (sound five20720))) (join (sound five20724) (join (sound five20728) (sound five20732)))))) : Span (FastGram.check) 20640 20736) i lo hi
end TuranK4Minus.ShapeChecks7.B215
