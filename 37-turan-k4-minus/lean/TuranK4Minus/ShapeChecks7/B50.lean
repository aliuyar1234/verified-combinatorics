import TuranK4Minus.FastFive
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B50
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five4800 : run (FastFive.check .five) 4800 4 = true := by decide +kernel
private theorem five4804 : run (FastFive.check .five) 4804 4 = true := by decide +kernel
private theorem five4808 : run (FastFive.check .five) 4808 4 = true := by decide +kernel
private theorem five4812 : run (FastFive.check .five) 4812 4 = true := by decide +kernel
private theorem five4816 : run (FastFive.check .five) 4816 4 = true := by decide +kernel
private theorem five4820 : run (FastFive.check .five) 4820 4 = true := by decide +kernel
private theorem five4824 : run (FastFive.check .five) 4824 4 = true := by decide +kernel
private theorem five4828 : run (FastFive.check .five) 4828 4 = true := by decide +kernel
private theorem five4832 : run (FastFive.check .five) 4832 4 = true := by decide +kernel
private theorem five4836 : run (FastFive.check .five) 4836 4 = true := by decide +kernel
private theorem five4840 : run (FastFive.check .five) 4840 4 = true := by decide +kernel
private theorem five4844 : run (FastFive.check .five) 4844 4 = true := by decide +kernel
private theorem five4848 : run (FastFive.check .five) 4848 4 = true := by decide +kernel
private theorem five4852 : run (FastFive.check .five) 4852 4 = true := by decide +kernel
private theorem five4856 : run (FastFive.check .five) 4856 4 = true := by decide +kernel
private theorem five4860 : run (FastFive.check .five) 4860 4 = true := by decide +kernel
private theorem five4864 : run (FastFive.check .five) 4864 4 = true := by decide +kernel
private theorem five4868 : run (FastFive.check .five) 4868 4 = true := by decide +kernel
private theorem five4872 : run (FastFive.check .five) 4872 4 = true := by decide +kernel
private theorem five4876 : run (FastFive.check .five) 4876 4 = true := by decide +kernel
private theorem five4880 : run (FastFive.check .five) 4880 4 = true := by decide +kernel
private theorem five4884 : run (FastFive.check .five) 4884 4 = true := by decide +kernel
private theorem five4888 : run (FastFive.check .five) 4888 4 = true := by decide +kernel
private theorem five4892 : run (FastFive.check .five) 4892 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 4800 4896 := by
  intro i lo hi
  rw [← FastFive.check_eq]
  exact ((join (join (join (join (sound five4800) (join (sound five4804) (sound five4808))) (join (sound five4812) (join (sound five4816) (sound five4820)))) (join (join (sound five4824) (join (sound five4828) (sound five4832))) (join (sound five4836) (join (sound five4840) (sound five4844))))) (join (join (join (sound five4848) (join (sound five4852) (sound five4856))) (join (sound five4860) (join (sound five4864) (sound five4868)))) (join (join (sound five4872) (join (sound five4876) (sound five4880))) (join (sound five4884) (join (sound five4888) (sound five4892)))))) : Span (FastFive.check .five) 4800 4896) i lo hi
end TuranK4Minus.ShapeChecks7.B50
