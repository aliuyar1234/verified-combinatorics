import TuranK4Minus.FastFive
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B58
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five5568 : run (FastFive.check .five) 5568 4 = true := by decide +kernel
private theorem five5572 : run (FastFive.check .five) 5572 4 = true := by decide +kernel
private theorem five5576 : run (FastFive.check .five) 5576 4 = true := by decide +kernel
private theorem five5580 : run (FastFive.check .five) 5580 4 = true := by decide +kernel
private theorem five5584 : run (FastFive.check .five) 5584 4 = true := by decide +kernel
private theorem five5588 : run (FastFive.check .five) 5588 4 = true := by decide +kernel
private theorem five5592 : run (FastFive.check .five) 5592 4 = true := by decide +kernel
private theorem five5596 : run (FastFive.check .five) 5596 4 = true := by decide +kernel
private theorem five5600 : run (FastFive.check .five) 5600 4 = true := by decide +kernel
private theorem five5604 : run (FastFive.check .five) 5604 4 = true := by decide +kernel
private theorem five5608 : run (FastFive.check .five) 5608 4 = true := by decide +kernel
private theorem five5612 : run (FastFive.check .five) 5612 4 = true := by decide +kernel
private theorem five5616 : run (FastFive.check .five) 5616 4 = true := by decide +kernel
private theorem five5620 : run (FastFive.check .five) 5620 4 = true := by decide +kernel
private theorem five5624 : run (FastFive.check .five) 5624 4 = true := by decide +kernel
private theorem five5628 : run (FastFive.check .five) 5628 4 = true := by decide +kernel
private theorem five5632 : run (FastFive.check .five) 5632 4 = true := by decide +kernel
private theorem five5636 : run (FastFive.check .five) 5636 4 = true := by decide +kernel
private theorem five5640 : run (FastFive.check .five) 5640 4 = true := by decide +kernel
private theorem five5644 : run (FastFive.check .five) 5644 4 = true := by decide +kernel
private theorem five5648 : run (FastFive.check .five) 5648 4 = true := by decide +kernel
private theorem five5652 : run (FastFive.check .five) 5652 4 = true := by decide +kernel
private theorem five5656 : run (FastFive.check .five) 5656 4 = true := by decide +kernel
private theorem five5660 : run (FastFive.check .five) 5660 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 5568 5664 := by
  intro i lo hi
  rw [← FastFive.check_eq]
  exact ((join (join (join (join (sound five5568) (join (sound five5572) (sound five5576))) (join (sound five5580) (join (sound five5584) (sound five5588)))) (join (join (sound five5592) (join (sound five5596) (sound five5600))) (join (sound five5604) (join (sound five5608) (sound five5612))))) (join (join (join (sound five5616) (join (sound five5620) (sound five5624))) (join (sound five5628) (join (sound five5632) (sound five5636)))) (join (join (sound five5640) (join (sound five5644) (sound five5648))) (join (sound five5652) (join (sound five5656) (sound five5660)))))) : Span (FastFive.check .five) 5568 5664) i lo hi
end TuranK4Minus.ShapeChecks7.B58
