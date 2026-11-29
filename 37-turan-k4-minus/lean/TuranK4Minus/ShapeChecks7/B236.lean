import TuranK4Minus.FastGram
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B236
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five22656 : run (FastGram.check) 22656 4 = true := by decide +kernel
private theorem five22660 : run (FastGram.check) 22660 4 = true := by decide +kernel
private theorem five22664 : run (FastGram.check) 22664 4 = true := by decide +kernel
private theorem five22668 : run (FastGram.check) 22668 4 = true := by decide +kernel
private theorem five22672 : run (FastGram.check) 22672 4 = true := by decide +kernel
private theorem five22676 : run (FastGram.check) 22676 4 = true := by decide +kernel
private theorem five22680 : run (FastGram.check) 22680 2 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 22656 22682 := by
  intro i lo hi
  rw [← FastGram.check_eq]
  exact ((join (join (sound five22656) (join (sound five22660) (sound five22664))) (join (join (sound five22668) (sound five22672)) (join (sound five22676) (sound five22680)))) : Span (FastGram.check) 22656 22682) i lo hi
end TuranK4Minus.ShapeChecks7.B236
