import TuranK4Minus.FastGram
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B145
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five13920 : run (FastGram.check) 13920 4 = true := by decide +kernel
private theorem five13924 : run (FastGram.check) 13924 4 = true := by decide +kernel
private theorem five13928 : run (FastGram.check) 13928 4 = true := by decide +kernel
private theorem five13932 : run (FastGram.check) 13932 4 = true := by decide +kernel
private theorem five13936 : run (FastGram.check) 13936 4 = true := by decide +kernel
private theorem five13940 : run (FastGram.check) 13940 4 = true := by decide +kernel
private theorem five13944 : run (FastGram.check) 13944 4 = true := by decide +kernel
private theorem five13948 : run (FastGram.check) 13948 4 = true := by decide +kernel
private theorem five13952 : run (FastGram.check) 13952 4 = true := by decide +kernel
private theorem five13956 : run (FastGram.check) 13956 4 = true := by decide +kernel
private theorem five13960 : run (FastGram.check) 13960 4 = true := by decide +kernel
private theorem five13964 : run (FastGram.check) 13964 4 = true := by decide +kernel
private theorem five13968 : run (FastGram.check) 13968 4 = true := by decide +kernel
private theorem five13972 : run (FastGram.check) 13972 4 = true := by decide +kernel
private theorem five13976 : run (FastGram.check) 13976 4 = true := by decide +kernel
private theorem five13980 : run (FastGram.check) 13980 4 = true := by decide +kernel
private theorem five13984 : run (FastGram.check) 13984 4 = true := by decide +kernel
private theorem five13988 : run (FastGram.check) 13988 4 = true := by decide +kernel
private theorem five13992 : run (FastGram.check) 13992 4 = true := by decide +kernel
private theorem five13996 : run (FastGram.check) 13996 4 = true := by decide +kernel
private theorem five14000 : run (FastGram.check) 14000 4 = true := by decide +kernel
private theorem five14004 : run (FastGram.check) 14004 4 = true := by decide +kernel
private theorem five14008 : run (FastGram.check) 14008 4 = true := by decide +kernel
private theorem five14012 : run (FastGram.check) 14012 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 13920 14016 := by
  intro i lo hi
  rw [← FastGram.check_eq]
  exact ((join (join (join (join (sound five13920) (join (sound five13924) (sound five13928))) (join (sound five13932) (join (sound five13936) (sound five13940)))) (join (join (sound five13944) (join (sound five13948) (sound five13952))) (join (sound five13956) (join (sound five13960) (sound five13964))))) (join (join (join (sound five13968) (join (sound five13972) (sound five13976))) (join (sound five13980) (join (sound five13984) (sound five13988)))) (join (join (sound five13992) (join (sound five13996) (sound five14000))) (join (sound five14004) (join (sound five14008) (sound five14012)))))) : Span (FastGram.check) 13920 14016) i lo hi
end TuranK4Minus.ShapeChecks7.B145
