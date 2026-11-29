import TuranK4Minus.FastGram
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B207
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five19872 : run (FastGram.check) 19872 4 = true := by decide +kernel
private theorem five19876 : run (FastGram.check) 19876 4 = true := by decide +kernel
private theorem five19880 : run (FastGram.check) 19880 4 = true := by decide +kernel
private theorem five19884 : run (FastGram.check) 19884 4 = true := by decide +kernel
private theorem five19888 : run (FastGram.check) 19888 4 = true := by decide +kernel
private theorem five19892 : run (FastGram.check) 19892 4 = true := by decide +kernel
private theorem five19896 : run (FastGram.check) 19896 4 = true := by decide +kernel
private theorem five19900 : run (FastGram.check) 19900 4 = true := by decide +kernel
private theorem five19904 : run (FastGram.check) 19904 4 = true := by decide +kernel
private theorem five19908 : run (FastGram.check) 19908 4 = true := by decide +kernel
private theorem five19912 : run (FastGram.check) 19912 4 = true := by decide +kernel
private theorem five19916 : run (FastGram.check) 19916 4 = true := by decide +kernel
private theorem five19920 : run (FastGram.check) 19920 4 = true := by decide +kernel
private theorem five19924 : run (FastGram.check) 19924 4 = true := by decide +kernel
private theorem five19928 : run (FastGram.check) 19928 4 = true := by decide +kernel
private theorem five19932 : run (FastGram.check) 19932 4 = true := by decide +kernel
private theorem five19936 : run (FastGram.check) 19936 4 = true := by decide +kernel
private theorem five19940 : run (FastGram.check) 19940 4 = true := by decide +kernel
private theorem five19944 : run (FastGram.check) 19944 4 = true := by decide +kernel
private theorem five19948 : run (FastGram.check) 19948 4 = true := by decide +kernel
private theorem five19952 : run (FastGram.check) 19952 4 = true := by decide +kernel
private theorem five19956 : run (FastGram.check) 19956 4 = true := by decide +kernel
private theorem five19960 : run (FastGram.check) 19960 4 = true := by decide +kernel
private theorem five19964 : run (FastGram.check) 19964 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 19872 19968 := by
  intro i lo hi
  rw [← FastGram.check_eq]
  exact ((join (join (join (join (sound five19872) (join (sound five19876) (sound five19880))) (join (sound five19884) (join (sound five19888) (sound five19892)))) (join (join (sound five19896) (join (sound five19900) (sound five19904))) (join (sound five19908) (join (sound five19912) (sound five19916))))) (join (join (join (sound five19920) (join (sound five19924) (sound five19928))) (join (sound five19932) (join (sound five19936) (sound five19940)))) (join (join (sound five19944) (join (sound five19948) (sound five19952))) (join (sound five19956) (join (sound five19960) (sound five19964)))))) : Span (FastGram.check) 19872 19968) i lo hi
end TuranK4Minus.ShapeChecks7.B207
