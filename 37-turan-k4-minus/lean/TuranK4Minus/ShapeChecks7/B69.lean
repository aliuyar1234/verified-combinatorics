import TuranK4Minus.FastFive
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B69
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five6624 : run (FastFive.check .five) 6624 4 = true := by decide +kernel
private theorem five6628 : run (FastFive.check .five) 6628 4 = true := by decide +kernel
private theorem five6632 : run (FastFive.check .five) 6632 4 = true := by decide +kernel
private theorem five6636 : run (FastFive.check .five) 6636 4 = true := by decide +kernel
private theorem five6640 : run (FastFive.check .five) 6640 4 = true := by decide +kernel
private theorem five6644 : run (FastFive.check .five) 6644 4 = true := by decide +kernel
private theorem five6648 : run (FastFive.check .five) 6648 4 = true := by decide +kernel
private theorem five6652 : run (FastFive.check .five) 6652 4 = true := by decide +kernel
private theorem five6656 : run (FastFive.check .five) 6656 4 = true := by decide +kernel
private theorem five6660 : run (FastFive.check .five) 6660 4 = true := by decide +kernel
private theorem five6664 : run (FastFive.check .five) 6664 4 = true := by decide +kernel
private theorem five6668 : run (FastFive.check .five) 6668 4 = true := by decide +kernel
private theorem five6672 : run (FastFive.check .five) 6672 4 = true := by decide +kernel
private theorem five6676 : run (FastFive.check .five) 6676 4 = true := by decide +kernel
private theorem five6680 : run (FastFive.check .five) 6680 4 = true := by decide +kernel
private theorem five6684 : run (FastFive.check .five) 6684 4 = true := by decide +kernel
private theorem five6688 : run (FastFive.check .five) 6688 4 = true := by decide +kernel
private theorem five6692 : run (FastFive.check .five) 6692 4 = true := by decide +kernel
private theorem five6696 : run (FastFive.check .five) 6696 4 = true := by decide +kernel
private theorem five6700 : run (FastFive.check .five) 6700 4 = true := by decide +kernel
private theorem five6704 : run (FastFive.check .five) 6704 4 = true := by decide +kernel
private theorem five6708 : run (FastFive.check .five) 6708 4 = true := by decide +kernel
private theorem five6712 : run (FastFive.check .five) 6712 4 = true := by decide +kernel
private theorem five6716 : run (FastFive.check .five) 6716 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 6624 6720 := by
  intro i lo hi
  rw [← FastFive.check_eq]
  exact ((join (join (join (join (sound five6624) (join (sound five6628) (sound five6632))) (join (sound five6636) (join (sound five6640) (sound five6644)))) (join (join (sound five6648) (join (sound five6652) (sound five6656))) (join (sound five6660) (join (sound five6664) (sound five6668))))) (join (join (join (sound five6672) (join (sound five6676) (sound five6680))) (join (sound five6684) (join (sound five6688) (sound five6692)))) (join (join (sound five6696) (join (sound five6700) (sound five6704))) (join (sound five6708) (join (sound five6712) (sound five6716)))))) : Span (FastFive.check .five) 6624 6720) i lo hi
end TuranK4Minus.ShapeChecks7.B69
