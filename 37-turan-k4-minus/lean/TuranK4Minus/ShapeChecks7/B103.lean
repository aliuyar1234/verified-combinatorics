import TuranK4Minus.FastGram
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B103
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five9888 : run (FastGram.check) 9888 4 = true := by decide +kernel
private theorem five9892 : run (FastGram.check) 9892 4 = true := by decide +kernel
private theorem five9896 : run (FastGram.check) 9896 4 = true := by decide +kernel
private theorem five9900 : run (FastGram.check) 9900 4 = true := by decide +kernel
private theorem five9904 : run (FastGram.check) 9904 4 = true := by decide +kernel
private theorem five9908 : run (FastGram.check) 9908 4 = true := by decide +kernel
private theorem five9912 : run (FastGram.check) 9912 4 = true := by decide +kernel
private theorem five9916 : run (FastGram.check) 9916 4 = true := by decide +kernel
private theorem five9920 : run (FastGram.check) 9920 4 = true := by decide +kernel
private theorem five9924 : run (FastGram.check) 9924 4 = true := by decide +kernel
private theorem five9928 : run (FastGram.check) 9928 4 = true := by decide +kernel
private theorem five9932 : run (FastGram.check) 9932 4 = true := by decide +kernel
private theorem five9936 : run (FastGram.check) 9936 4 = true := by decide +kernel
private theorem five9940 : run (FastGram.check) 9940 4 = true := by decide +kernel
private theorem five9944 : run (FastGram.check) 9944 4 = true := by decide +kernel
private theorem five9948 : run (FastGram.check) 9948 4 = true := by decide +kernel
private theorem five9952 : run (FastGram.check) 9952 4 = true := by decide +kernel
private theorem five9956 : run (FastGram.check) 9956 4 = true := by decide +kernel
private theorem five9960 : run (FastGram.check) 9960 4 = true := by decide +kernel
private theorem five9964 : run (FastGram.check) 9964 4 = true := by decide +kernel
private theorem five9968 : run (FastGram.check) 9968 4 = true := by decide +kernel
private theorem five9972 : run (FastGram.check) 9972 4 = true := by decide +kernel
private theorem five9976 : run (FastGram.check) 9976 4 = true := by decide +kernel
private theorem five9980 : run (FastGram.check) 9980 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 9888 9984 := by
  intro i lo hi
  rw [← FastGram.check_eq]
  exact ((join (join (join (join (sound five9888) (join (sound five9892) (sound five9896))) (join (sound five9900) (join (sound five9904) (sound five9908)))) (join (join (sound five9912) (join (sound five9916) (sound five9920))) (join (sound five9924) (join (sound five9928) (sound five9932))))) (join (join (join (sound five9936) (join (sound five9940) (sound five9944))) (join (sound five9948) (join (sound five9952) (sound five9956)))) (join (join (sound five9960) (join (sound five9964) (sound five9968))) (join (sound five9972) (join (sound five9976) (sound five9980)))))) : Span (FastGram.check) 9888 9984) i lo hi
end TuranK4Minus.ShapeChecks7.B103
