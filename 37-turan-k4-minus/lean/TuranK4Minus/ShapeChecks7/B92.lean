import TuranK4Minus.FastFive
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B92
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five8832 : run (FastFive.check .five) 8832 4 = true := by decide +kernel
private theorem five8836 : run (FastFive.check .five) 8836 4 = true := by decide +kernel
private theorem five8840 : run (FastFive.check .five) 8840 4 = true := by decide +kernel
private theorem five8844 : run (FastFive.check .five) 8844 4 = true := by decide +kernel
private theorem five8848 : run (FastFive.check .five) 8848 4 = true := by decide +kernel
private theorem five8852 : run (FastFive.check .five) 8852 4 = true := by decide +kernel
private theorem five8856 : run (FastFive.check .five) 8856 4 = true := by decide +kernel
private theorem five8860 : run (FastFive.check .five) 8860 4 = true := by decide +kernel
private theorem five8864 : run (FastFive.check .five) 8864 4 = true := by decide +kernel
private theorem five8868 : run (FastFive.check .five) 8868 4 = true := by decide +kernel
private theorem five8872 : run (FastFive.check .five) 8872 4 = true := by decide +kernel
private theorem five8876 : run (FastFive.check .five) 8876 4 = true := by decide +kernel
private theorem five8880 : run (FastFive.check .five) 8880 4 = true := by decide +kernel
private theorem five8884 : run (FastFive.check .five) 8884 4 = true := by decide +kernel
private theorem five8888 : run (FastFive.check .five) 8888 4 = true := by decide +kernel
private theorem five8892 : run (FastFive.check .five) 8892 4 = true := by decide +kernel
private theorem five8896 : run (FastFive.check .five) 8896 4 = true := by decide +kernel
private theorem five8900 : run (FastFive.check .five) 8900 4 = true := by decide +kernel
private theorem five8904 : run (FastFive.check .five) 8904 4 = true := by decide +kernel
private theorem five8908 : run (FastFive.check .five) 8908 4 = true := by decide +kernel
private theorem five8912 : run (FastFive.check .five) 8912 4 = true := by decide +kernel
private theorem five8916 : run (FastFive.check .five) 8916 4 = true := by decide +kernel
private theorem five8920 : run (FastFive.check .five) 8920 4 = true := by decide +kernel
private theorem five8924 : run (FastFive.check .five) 8924 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 8832 8928 := by
  intro i lo hi
  rw [← FastFive.check_eq]
  exact ((join (join (join (join (sound five8832) (join (sound five8836) (sound five8840))) (join (sound five8844) (join (sound five8848) (sound five8852)))) (join (join (sound five8856) (join (sound five8860) (sound five8864))) (join (sound five8868) (join (sound five8872) (sound five8876))))) (join (join (join (sound five8880) (join (sound five8884) (sound five8888))) (join (sound five8892) (join (sound five8896) (sound five8900)))) (join (join (sound five8904) (join (sound five8908) (sound five8912))) (join (sound five8916) (join (sound five8920) (sound five8924)))))) : Span (FastFive.check .five) 8832 8928) i lo hi
end TuranK4Minus.ShapeChecks7.B92
