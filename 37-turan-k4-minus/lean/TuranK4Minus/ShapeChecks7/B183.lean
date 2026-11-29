import TuranK4Minus.FastGram
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B183
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five17568 : run (FastGram.check) 17568 4 = true := by decide +kernel
private theorem five17572 : run (FastGram.check) 17572 4 = true := by decide +kernel
private theorem five17576 : run (FastGram.check) 17576 4 = true := by decide +kernel
private theorem five17580 : run (FastGram.check) 17580 4 = true := by decide +kernel
private theorem five17584 : run (FastGram.check) 17584 4 = true := by decide +kernel
private theorem five17588 : run (FastGram.check) 17588 4 = true := by decide +kernel
private theorem five17592 : run (FastGram.check) 17592 4 = true := by decide +kernel
private theorem five17596 : run (FastGram.check) 17596 4 = true := by decide +kernel
private theorem five17600 : run (FastGram.check) 17600 4 = true := by decide +kernel
private theorem five17604 : run (FastGram.check) 17604 4 = true := by decide +kernel
private theorem five17608 : run (FastGram.check) 17608 4 = true := by decide +kernel
private theorem five17612 : run (FastGram.check) 17612 4 = true := by decide +kernel
private theorem five17616 : run (FastGram.check) 17616 4 = true := by decide +kernel
private theorem five17620 : run (FastGram.check) 17620 4 = true := by decide +kernel
private theorem five17624 : run (FastGram.check) 17624 4 = true := by decide +kernel
private theorem five17628 : run (FastGram.check) 17628 4 = true := by decide +kernel
private theorem five17632 : run (FastGram.check) 17632 4 = true := by decide +kernel
private theorem five17636 : run (FastGram.check) 17636 4 = true := by decide +kernel
private theorem five17640 : run (FastGram.check) 17640 4 = true := by decide +kernel
private theorem five17644 : run (FastGram.check) 17644 4 = true := by decide +kernel
private theorem five17648 : run (FastGram.check) 17648 4 = true := by decide +kernel
private theorem five17652 : run (FastGram.check) 17652 4 = true := by decide +kernel
private theorem five17656 : run (FastGram.check) 17656 4 = true := by decide +kernel
private theorem five17660 : run (FastGram.check) 17660 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 17568 17664 := by
  intro i lo hi
  rw [← FastGram.check_eq]
  exact ((join (join (join (join (sound five17568) (join (sound five17572) (sound five17576))) (join (sound five17580) (join (sound five17584) (sound five17588)))) (join (join (sound five17592) (join (sound five17596) (sound five17600))) (join (sound five17604) (join (sound five17608) (sound five17612))))) (join (join (join (sound five17616) (join (sound five17620) (sound five17624))) (join (sound five17628) (join (sound five17632) (sound five17636)))) (join (join (sound five17640) (join (sound five17644) (sound five17648))) (join (sound five17652) (join (sound five17656) (sound five17660)))))) : Span (FastGram.check) 17568 17664) i lo hi
end TuranK4Minus.ShapeChecks7.B183
