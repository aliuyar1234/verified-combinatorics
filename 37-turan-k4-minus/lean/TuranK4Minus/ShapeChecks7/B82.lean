import TuranK4Minus.FastFive
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B82
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five7872 : run (FastFive.check .five) 7872 4 = true := by decide +kernel
private theorem five7876 : run (FastFive.check .five) 7876 4 = true := by decide +kernel
private theorem five7880 : run (FastFive.check .five) 7880 4 = true := by decide +kernel
private theorem five7884 : run (FastFive.check .five) 7884 4 = true := by decide +kernel
private theorem five7888 : run (FastFive.check .five) 7888 4 = true := by decide +kernel
private theorem five7892 : run (FastFive.check .five) 7892 4 = true := by decide +kernel
private theorem five7896 : run (FastFive.check .five) 7896 4 = true := by decide +kernel
private theorem five7900 : run (FastFive.check .five) 7900 4 = true := by decide +kernel
private theorem five7904 : run (FastFive.check .five) 7904 4 = true := by decide +kernel
private theorem five7908 : run (FastFive.check .five) 7908 4 = true := by decide +kernel
private theorem five7912 : run (FastFive.check .five) 7912 4 = true := by decide +kernel
private theorem five7916 : run (FastFive.check .five) 7916 4 = true := by decide +kernel
private theorem five7920 : run (FastFive.check .five) 7920 4 = true := by decide +kernel
private theorem five7924 : run (FastFive.check .five) 7924 4 = true := by decide +kernel
private theorem five7928 : run (FastFive.check .five) 7928 4 = true := by decide +kernel
private theorem five7932 : run (FastFive.check .five) 7932 4 = true := by decide +kernel
private theorem five7936 : run (FastFive.check .five) 7936 4 = true := by decide +kernel
private theorem five7940 : run (FastFive.check .five) 7940 4 = true := by decide +kernel
private theorem five7944 : run (FastFive.check .five) 7944 4 = true := by decide +kernel
private theorem five7948 : run (FastFive.check .five) 7948 4 = true := by decide +kernel
private theorem five7952 : run (FastFive.check .five) 7952 4 = true := by decide +kernel
private theorem five7956 : run (FastFive.check .five) 7956 4 = true := by decide +kernel
private theorem five7960 : run (FastFive.check .five) 7960 4 = true := by decide +kernel
private theorem five7964 : run (FastFive.check .five) 7964 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 7872 7968 := by
  intro i lo hi
  rw [← FastFive.check_eq]
  exact ((join (join (join (join (sound five7872) (join (sound five7876) (sound five7880))) (join (sound five7884) (join (sound five7888) (sound five7892)))) (join (join (sound five7896) (join (sound five7900) (sound five7904))) (join (sound five7908) (join (sound five7912) (sound five7916))))) (join (join (join (sound five7920) (join (sound five7924) (sound five7928))) (join (sound five7932) (join (sound five7936) (sound five7940)))) (join (join (sound five7944) (join (sound five7948) (sound five7952))) (join (sound five7956) (join (sound five7960) (sound five7964)))))) : Span (FastFive.check .five) 7872 7968) i lo hi
end TuranK4Minus.ShapeChecks7.B82
