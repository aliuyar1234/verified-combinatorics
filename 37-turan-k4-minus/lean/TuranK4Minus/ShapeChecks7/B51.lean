import TuranK4Minus.FastFive
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B51
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five4896 : run (FastFive.check .five) 4896 4 = true := by decide +kernel
private theorem five4900 : run (FastFive.check .five) 4900 4 = true := by decide +kernel
private theorem five4904 : run (FastFive.check .five) 4904 4 = true := by decide +kernel
private theorem five4908 : run (FastFive.check .five) 4908 4 = true := by decide +kernel
private theorem five4912 : run (FastFive.check .five) 4912 4 = true := by decide +kernel
private theorem five4916 : run (FastFive.check .five) 4916 4 = true := by decide +kernel
private theorem five4920 : run (FastFive.check .five) 4920 4 = true := by decide +kernel
private theorem five4924 : run (FastFive.check .five) 4924 4 = true := by decide +kernel
private theorem five4928 : run (FastFive.check .five) 4928 4 = true := by decide +kernel
private theorem five4932 : run (FastFive.check .five) 4932 4 = true := by decide +kernel
private theorem five4936 : run (FastFive.check .five) 4936 4 = true := by decide +kernel
private theorem five4940 : run (FastFive.check .five) 4940 4 = true := by decide +kernel
private theorem five4944 : run (FastFive.check .five) 4944 4 = true := by decide +kernel
private theorem five4948 : run (FastFive.check .five) 4948 4 = true := by decide +kernel
private theorem five4952 : run (FastFive.check .five) 4952 4 = true := by decide +kernel
private theorem five4956 : run (FastFive.check .five) 4956 4 = true := by decide +kernel
private theorem five4960 : run (FastFive.check .five) 4960 4 = true := by decide +kernel
private theorem five4964 : run (FastFive.check .five) 4964 4 = true := by decide +kernel
private theorem five4968 : run (FastFive.check .five) 4968 4 = true := by decide +kernel
private theorem five4972 : run (FastFive.check .five) 4972 4 = true := by decide +kernel
private theorem five4976 : run (FastFive.check .five) 4976 4 = true := by decide +kernel
private theorem five4980 : run (FastFive.check .five) 4980 4 = true := by decide +kernel
private theorem five4984 : run (FastFive.check .five) 4984 4 = true := by decide +kernel
private theorem five4988 : run (FastFive.check .five) 4988 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 4896 4992 := by
  intro i lo hi
  rw [← FastFive.check_eq]
  exact ((join (join (join (join (sound five4896) (join (sound five4900) (sound five4904))) (join (sound five4908) (join (sound five4912) (sound five4916)))) (join (join (sound five4920) (join (sound five4924) (sound five4928))) (join (sound five4932) (join (sound five4936) (sound five4940))))) (join (join (join (sound five4944) (join (sound five4948) (sound five4952))) (join (sound five4956) (join (sound five4960) (sound five4964)))) (join (join (sound five4968) (join (sound five4972) (sound five4976))) (join (sound five4980) (join (sound five4984) (sound five4988)))))) : Span (FastFive.check .five) 4896 4992) i lo hi
end TuranK4Minus.ShapeChecks7.B51
