import TuranK4Minus.FastFive
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B59
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five5664 : run (FastFive.check .five) 5664 4 = true := by decide +kernel
private theorem five5668 : run (FastFive.check .five) 5668 4 = true := by decide +kernel
private theorem five5672 : run (FastFive.check .five) 5672 4 = true := by decide +kernel
private theorem five5676 : run (FastFive.check .five) 5676 4 = true := by decide +kernel
private theorem five5680 : run (FastFive.check .five) 5680 4 = true := by decide +kernel
private theorem five5684 : run (FastFive.check .five) 5684 4 = true := by decide +kernel
private theorem five5688 : run (FastFive.check .five) 5688 4 = true := by decide +kernel
private theorem five5692 : run (FastFive.check .five) 5692 4 = true := by decide +kernel
private theorem five5696 : run (FastFive.check .five) 5696 4 = true := by decide +kernel
private theorem five5700 : run (FastFive.check .five) 5700 4 = true := by decide +kernel
private theorem five5704 : run (FastFive.check .five) 5704 4 = true := by decide +kernel
private theorem five5708 : run (FastFive.check .five) 5708 4 = true := by decide +kernel
private theorem five5712 : run (FastFive.check .five) 5712 4 = true := by decide +kernel
private theorem five5716 : run (FastFive.check .five) 5716 4 = true := by decide +kernel
private theorem five5720 : run (FastFive.check .five) 5720 4 = true := by decide +kernel
private theorem five5724 : run (FastFive.check .five) 5724 4 = true := by decide +kernel
private theorem five5728 : run (FastFive.check .five) 5728 4 = true := by decide +kernel
private theorem five5732 : run (FastFive.check .five) 5732 4 = true := by decide +kernel
private theorem five5736 : run (FastFive.check .five) 5736 4 = true := by decide +kernel
private theorem five5740 : run (FastFive.check .five) 5740 4 = true := by decide +kernel
private theorem five5744 : run (FastFive.check .five) 5744 4 = true := by decide +kernel
private theorem five5748 : run (FastFive.check .five) 5748 4 = true := by decide +kernel
private theorem five5752 : run (FastFive.check .five) 5752 4 = true := by decide +kernel
private theorem five5756 : run (FastFive.check .five) 5756 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 5664 5760 := by
  intro i lo hi
  rw [← FastFive.check_eq]
  exact ((join (join (join (join (sound five5664) (join (sound five5668) (sound five5672))) (join (sound five5676) (join (sound five5680) (sound five5684)))) (join (join (sound five5688) (join (sound five5692) (sound five5696))) (join (sound five5700) (join (sound five5704) (sound five5708))))) (join (join (join (sound five5712) (join (sound five5716) (sound five5720))) (join (sound five5724) (join (sound five5728) (sound five5732)))) (join (join (sound five5736) (join (sound five5740) (sound five5744))) (join (sound five5748) (join (sound five5752) (sound five5756)))))) : Span (FastFive.check .five) 5664 5760) i lo hi
end TuranK4Minus.ShapeChecks7.B59
