import TuranK4Minus.FastFive
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B83
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five7968 : run (FastFive.check .five) 7968 4 = true := by decide +kernel
private theorem five7972 : run (FastFive.check .five) 7972 4 = true := by decide +kernel
private theorem five7976 : run (FastFive.check .five) 7976 4 = true := by decide +kernel
private theorem five7980 : run (FastFive.check .five) 7980 4 = true := by decide +kernel
private theorem five7984 : run (FastFive.check .five) 7984 4 = true := by decide +kernel
private theorem five7988 : run (FastFive.check .five) 7988 4 = true := by decide +kernel
private theorem five7992 : run (FastFive.check .five) 7992 4 = true := by decide +kernel
private theorem five7996 : run (FastFive.check .five) 7996 4 = true := by decide +kernel
private theorem five8000 : run (FastFive.check .five) 8000 4 = true := by decide +kernel
private theorem five8004 : run (FastFive.check .five) 8004 4 = true := by decide +kernel
private theorem five8008 : run (FastFive.check .five) 8008 4 = true := by decide +kernel
private theorem five8012 : run (FastFive.check .five) 8012 4 = true := by decide +kernel
private theorem five8016 : run (FastFive.check .five) 8016 4 = true := by decide +kernel
private theorem five8020 : run (FastFive.check .five) 8020 4 = true := by decide +kernel
private theorem five8024 : run (FastFive.check .five) 8024 4 = true := by decide +kernel
private theorem five8028 : run (FastFive.check .five) 8028 4 = true := by decide +kernel
private theorem five8032 : run (FastFive.check .five) 8032 4 = true := by decide +kernel
private theorem five8036 : run (FastFive.check .five) 8036 4 = true := by decide +kernel
private theorem five8040 : run (FastFive.check .five) 8040 4 = true := by decide +kernel
private theorem five8044 : run (FastFive.check .five) 8044 4 = true := by decide +kernel
private theorem five8048 : run (FastFive.check .five) 8048 4 = true := by decide +kernel
private theorem five8052 : run (FastFive.check .five) 8052 4 = true := by decide +kernel
private theorem five8056 : run (FastFive.check .five) 8056 4 = true := by decide +kernel
private theorem five8060 : run (FastFive.check .five) 8060 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 7968 8064 := by
  intro i lo hi
  rw [← FastFive.check_eq]
  exact ((join (join (join (join (sound five7968) (join (sound five7972) (sound five7976))) (join (sound five7980) (join (sound five7984) (sound five7988)))) (join (join (sound five7992) (join (sound five7996) (sound five8000))) (join (sound five8004) (join (sound five8008) (sound five8012))))) (join (join (join (sound five8016) (join (sound five8020) (sound five8024))) (join (sound five8028) (join (sound five8032) (sound five8036)))) (join (join (sound five8040) (join (sound five8044) (sound five8048))) (join (sound five8052) (join (sound five8056) (sound five8060)))))) : Span (FastFive.check .five) 7968 8064) i lo hi
end TuranK4Minus.ShapeChecks7.B83
