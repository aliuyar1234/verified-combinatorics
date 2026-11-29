import TuranK4Minus.FastFive
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B81
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five7776 : run (FastFive.check .five) 7776 4 = true := by decide +kernel
private theorem five7780 : run (FastFive.check .five) 7780 4 = true := by decide +kernel
private theorem five7784 : run (FastFive.check .five) 7784 4 = true := by decide +kernel
private theorem five7788 : run (FastFive.check .five) 7788 4 = true := by decide +kernel
private theorem five7792 : run (FastFive.check .five) 7792 4 = true := by decide +kernel
private theorem five7796 : run (FastFive.check .five) 7796 4 = true := by decide +kernel
private theorem five7800 : run (FastFive.check .five) 7800 4 = true := by decide +kernel
private theorem five7804 : run (FastFive.check .five) 7804 4 = true := by decide +kernel
private theorem five7808 : run (FastFive.check .five) 7808 4 = true := by decide +kernel
private theorem five7812 : run (FastFive.check .five) 7812 4 = true := by decide +kernel
private theorem five7816 : run (FastFive.check .five) 7816 4 = true := by decide +kernel
private theorem five7820 : run (FastFive.check .five) 7820 4 = true := by decide +kernel
private theorem five7824 : run (FastFive.check .five) 7824 4 = true := by decide +kernel
private theorem five7828 : run (FastFive.check .five) 7828 4 = true := by decide +kernel
private theorem five7832 : run (FastFive.check .five) 7832 4 = true := by decide +kernel
private theorem five7836 : run (FastFive.check .five) 7836 4 = true := by decide +kernel
private theorem five7840 : run (FastFive.check .five) 7840 4 = true := by decide +kernel
private theorem five7844 : run (FastFive.check .five) 7844 4 = true := by decide +kernel
private theorem five7848 : run (FastFive.check .five) 7848 4 = true := by decide +kernel
private theorem five7852 : run (FastFive.check .five) 7852 4 = true := by decide +kernel
private theorem five7856 : run (FastFive.check .five) 7856 4 = true := by decide +kernel
private theorem five7860 : run (FastFive.check .five) 7860 4 = true := by decide +kernel
private theorem five7864 : run (FastFive.check .five) 7864 4 = true := by decide +kernel
private theorem five7868 : run (FastFive.check .five) 7868 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 7776 7872 := by
  intro i lo hi
  rw [← FastFive.check_eq]
  exact ((join (join (join (join (sound five7776) (join (sound five7780) (sound five7784))) (join (sound five7788) (join (sound five7792) (sound five7796)))) (join (join (sound five7800) (join (sound five7804) (sound five7808))) (join (sound five7812) (join (sound five7816) (sound five7820))))) (join (join (join (sound five7824) (join (sound five7828) (sound five7832))) (join (sound five7836) (join (sound five7840) (sound five7844)))) (join (join (sound five7848) (join (sound five7852) (sound five7856))) (join (sound five7860) (join (sound five7864) (sound five7868)))))) : Span (FastFive.check .five) 7776 7872) i lo hi
end TuranK4Minus.ShapeChecks7.B81
