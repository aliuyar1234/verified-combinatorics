import TuranK4Minus.FastGram
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B104
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five9984 : run (FastGram.check) 9984 4 = true := by decide +kernel
private theorem five9988 : run (FastGram.check) 9988 4 = true := by decide +kernel
private theorem five9992 : run (FastGram.check) 9992 4 = true := by decide +kernel
private theorem five9996 : run (FastGram.check) 9996 4 = true := by decide +kernel
private theorem five10000 : run (FastGram.check) 10000 4 = true := by decide +kernel
private theorem five10004 : run (FastGram.check) 10004 4 = true := by decide +kernel
private theorem five10008 : run (FastGram.check) 10008 4 = true := by decide +kernel
private theorem five10012 : run (FastGram.check) 10012 4 = true := by decide +kernel
private theorem five10016 : run (FastGram.check) 10016 4 = true := by decide +kernel
private theorem five10020 : run (FastGram.check) 10020 4 = true := by decide +kernel
private theorem five10024 : run (FastGram.check) 10024 4 = true := by decide +kernel
private theorem five10028 : run (FastGram.check) 10028 4 = true := by decide +kernel
private theorem five10032 : run (FastGram.check) 10032 4 = true := by decide +kernel
private theorem five10036 : run (FastGram.check) 10036 4 = true := by decide +kernel
private theorem five10040 : run (FastGram.check) 10040 4 = true := by decide +kernel
private theorem five10044 : run (FastGram.check) 10044 4 = true := by decide +kernel
private theorem five10048 : run (FastGram.check) 10048 4 = true := by decide +kernel
private theorem five10052 : run (FastGram.check) 10052 4 = true := by decide +kernel
private theorem five10056 : run (FastGram.check) 10056 4 = true := by decide +kernel
private theorem five10060 : run (FastGram.check) 10060 4 = true := by decide +kernel
private theorem five10064 : run (FastGram.check) 10064 4 = true := by decide +kernel
private theorem five10068 : run (FastGram.check) 10068 4 = true := by decide +kernel
private theorem five10072 : run (FastGram.check) 10072 4 = true := by decide +kernel
private theorem five10076 : run (FastGram.check) 10076 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 9984 10080 := by
  intro i lo hi
  rw [← FastGram.check_eq]
  exact ((join (join (join (join (sound five9984) (join (sound five9988) (sound five9992))) (join (sound five9996) (join (sound five10000) (sound five10004)))) (join (join (sound five10008) (join (sound five10012) (sound five10016))) (join (sound five10020) (join (sound five10024) (sound five10028))))) (join (join (join (sound five10032) (join (sound five10036) (sound five10040))) (join (sound five10044) (join (sound five10048) (sound five10052)))) (join (join (sound five10056) (join (sound five10060) (sound five10064))) (join (sound five10068) (join (sound five10072) (sound five10076)))))) : Span (FastGram.check) 9984 10080) i lo hi
end TuranK4Minus.ShapeChecks7.B104
