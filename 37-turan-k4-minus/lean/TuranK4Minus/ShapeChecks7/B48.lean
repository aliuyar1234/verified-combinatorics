import TuranK4Minus.FastFive
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B48
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five4608 : run (FastFive.check .five) 4608 4 = true := by decide +kernel
private theorem five4612 : run (FastFive.check .five) 4612 4 = true := by decide +kernel
private theorem five4616 : run (FastFive.check .five) 4616 4 = true := by decide +kernel
private theorem five4620 : run (FastFive.check .five) 4620 4 = true := by decide +kernel
private theorem five4624 : run (FastFive.check .five) 4624 4 = true := by decide +kernel
private theorem five4628 : run (FastFive.check .five) 4628 4 = true := by decide +kernel
private theorem five4632 : run (FastFive.check .five) 4632 4 = true := by decide +kernel
private theorem five4636 : run (FastFive.check .five) 4636 4 = true := by decide +kernel
private theorem five4640 : run (FastFive.check .five) 4640 4 = true := by decide +kernel
private theorem five4644 : run (FastFive.check .five) 4644 4 = true := by decide +kernel
private theorem five4648 : run (FastFive.check .five) 4648 4 = true := by decide +kernel
private theorem five4652 : run (FastFive.check .five) 4652 4 = true := by decide +kernel
private theorem five4656 : run (FastFive.check .five) 4656 4 = true := by decide +kernel
private theorem five4660 : run (FastFive.check .five) 4660 4 = true := by decide +kernel
private theorem five4664 : run (FastFive.check .five) 4664 4 = true := by decide +kernel
private theorem five4668 : run (FastFive.check .five) 4668 4 = true := by decide +kernel
private theorem five4672 : run (FastFive.check .five) 4672 4 = true := by decide +kernel
private theorem five4676 : run (FastFive.check .five) 4676 4 = true := by decide +kernel
private theorem five4680 : run (FastFive.check .five) 4680 4 = true := by decide +kernel
private theorem five4684 : run (FastFive.check .five) 4684 4 = true := by decide +kernel
private theorem five4688 : run (FastFive.check .five) 4688 4 = true := by decide +kernel
private theorem five4692 : run (FastFive.check .five) 4692 4 = true := by decide +kernel
private theorem five4696 : run (FastFive.check .five) 4696 4 = true := by decide +kernel
private theorem five4700 : run (FastFive.check .five) 4700 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 4608 4704 := by
  intro i lo hi
  rw [← FastFive.check_eq]
  exact ((join (join (join (join (sound five4608) (join (sound five4612) (sound five4616))) (join (sound five4620) (join (sound five4624) (sound five4628)))) (join (join (sound five4632) (join (sound five4636) (sound five4640))) (join (sound five4644) (join (sound five4648) (sound five4652))))) (join (join (join (sound five4656) (join (sound five4660) (sound five4664))) (join (sound five4668) (join (sound five4672) (sound five4676)))) (join (join (sound five4680) (join (sound five4684) (sound five4688))) (join (sound five4692) (join (sound five4696) (sound five4700)))))) : Span (FastFive.check .five) 4608 4704) i lo hi
end TuranK4Minus.ShapeChecks7.B48
