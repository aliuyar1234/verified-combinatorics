import TuranK4Minus.FastFive
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B47
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five4512 : run (FastFive.check .five) 4512 4 = true := by decide +kernel
private theorem five4516 : run (FastFive.check .five) 4516 4 = true := by decide +kernel
private theorem five4520 : run (FastFive.check .five) 4520 4 = true := by decide +kernel
private theorem five4524 : run (FastFive.check .five) 4524 4 = true := by decide +kernel
private theorem five4528 : run (FastFive.check .five) 4528 4 = true := by decide +kernel
private theorem five4532 : run (FastFive.check .five) 4532 4 = true := by decide +kernel
private theorem five4536 : run (FastFive.check .five) 4536 4 = true := by decide +kernel
private theorem five4540 : run (FastFive.check .five) 4540 4 = true := by decide +kernel
private theorem five4544 : run (FastFive.check .five) 4544 4 = true := by decide +kernel
private theorem five4548 : run (FastFive.check .five) 4548 4 = true := by decide +kernel
private theorem five4552 : run (FastFive.check .five) 4552 4 = true := by decide +kernel
private theorem five4556 : run (FastFive.check .five) 4556 4 = true := by decide +kernel
private theorem five4560 : run (FastFive.check .five) 4560 4 = true := by decide +kernel
private theorem five4564 : run (FastFive.check .five) 4564 4 = true := by decide +kernel
private theorem five4568 : run (FastFive.check .five) 4568 4 = true := by decide +kernel
private theorem five4572 : run (FastFive.check .five) 4572 4 = true := by decide +kernel
private theorem five4576 : run (FastFive.check .five) 4576 4 = true := by decide +kernel
private theorem five4580 : run (FastFive.check .five) 4580 4 = true := by decide +kernel
private theorem five4584 : run (FastFive.check .five) 4584 4 = true := by decide +kernel
private theorem five4588 : run (FastFive.check .five) 4588 4 = true := by decide +kernel
private theorem five4592 : run (FastFive.check .five) 4592 4 = true := by decide +kernel
private theorem five4596 : run (FastFive.check .five) 4596 4 = true := by decide +kernel
private theorem five4600 : run (FastFive.check .five) 4600 4 = true := by decide +kernel
private theorem five4604 : run (FastFive.check .five) 4604 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 4512 4608 := by
  intro i lo hi
  rw [← FastFive.check_eq]
  exact ((join (join (join (join (sound five4512) (join (sound five4516) (sound five4520))) (join (sound five4524) (join (sound five4528) (sound five4532)))) (join (join (sound five4536) (join (sound five4540) (sound five4544))) (join (sound five4548) (join (sound five4552) (sound five4556))))) (join (join (join (sound five4560) (join (sound five4564) (sound five4568))) (join (sound five4572) (join (sound five4576) (sound five4580)))) (join (join (sound five4584) (join (sound five4588) (sound five4592))) (join (sound five4596) (join (sound five4600) (sound five4604)))))) : Span (FastFive.check .five) 4512 4608) i lo hi
end TuranK4Minus.ShapeChecks7.B47
