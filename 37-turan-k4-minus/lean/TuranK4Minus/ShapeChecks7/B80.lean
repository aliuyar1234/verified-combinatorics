import TuranK4Minus.FastFive
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B80
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five7680 : run (FastFive.check .five) 7680 4 = true := by decide +kernel
private theorem five7684 : run (FastFive.check .five) 7684 4 = true := by decide +kernel
private theorem five7688 : run (FastFive.check .five) 7688 4 = true := by decide +kernel
private theorem five7692 : run (FastFive.check .five) 7692 4 = true := by decide +kernel
private theorem five7696 : run (FastFive.check .five) 7696 4 = true := by decide +kernel
private theorem five7700 : run (FastFive.check .five) 7700 4 = true := by decide +kernel
private theorem five7704 : run (FastFive.check .five) 7704 4 = true := by decide +kernel
private theorem five7708 : run (FastFive.check .five) 7708 4 = true := by decide +kernel
private theorem five7712 : run (FastFive.check .five) 7712 4 = true := by decide +kernel
private theorem five7716 : run (FastFive.check .five) 7716 4 = true := by decide +kernel
private theorem five7720 : run (FastFive.check .five) 7720 4 = true := by decide +kernel
private theorem five7724 : run (FastFive.check .five) 7724 4 = true := by decide +kernel
private theorem five7728 : run (FastFive.check .five) 7728 4 = true := by decide +kernel
private theorem five7732 : run (FastFive.check .five) 7732 4 = true := by decide +kernel
private theorem five7736 : run (FastFive.check .five) 7736 4 = true := by decide +kernel
private theorem five7740 : run (FastFive.check .five) 7740 4 = true := by decide +kernel
private theorem five7744 : run (FastFive.check .five) 7744 4 = true := by decide +kernel
private theorem five7748 : run (FastFive.check .five) 7748 4 = true := by decide +kernel
private theorem five7752 : run (FastFive.check .five) 7752 4 = true := by decide +kernel
private theorem five7756 : run (FastFive.check .five) 7756 4 = true := by decide +kernel
private theorem five7760 : run (FastFive.check .five) 7760 4 = true := by decide +kernel
private theorem five7764 : run (FastFive.check .five) 7764 4 = true := by decide +kernel
private theorem five7768 : run (FastFive.check .five) 7768 4 = true := by decide +kernel
private theorem five7772 : run (FastFive.check .five) 7772 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 7680 7776 := by
  intro i lo hi
  rw [← FastFive.check_eq]
  exact ((join (join (join (join (sound five7680) (join (sound five7684) (sound five7688))) (join (sound five7692) (join (sound five7696) (sound five7700)))) (join (join (sound five7704) (join (sound five7708) (sound five7712))) (join (sound five7716) (join (sound five7720) (sound five7724))))) (join (join (join (sound five7728) (join (sound five7732) (sound five7736))) (join (sound five7740) (join (sound five7744) (sound five7748)))) (join (join (sound five7752) (join (sound five7756) (sound five7760))) (join (sound five7764) (join (sound five7768) (sound five7772)))))) : Span (FastFive.check .five) 7680 7776) i lo hi
end TuranK4Minus.ShapeChecks7.B80
