import TuranK4Minus.FastGram
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B177
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five16992 : run (FastGram.check) 16992 4 = true := by decide +kernel
private theorem five16996 : run (FastGram.check) 16996 4 = true := by decide +kernel
private theorem five17000 : run (FastGram.check) 17000 4 = true := by decide +kernel
private theorem five17004 : run (FastGram.check) 17004 4 = true := by decide +kernel
private theorem five17008 : run (FastGram.check) 17008 4 = true := by decide +kernel
private theorem five17012 : run (FastGram.check) 17012 4 = true := by decide +kernel
private theorem five17016 : run (FastGram.check) 17016 4 = true := by decide +kernel
private theorem five17020 : run (FastGram.check) 17020 4 = true := by decide +kernel
private theorem five17024 : run (FastGram.check) 17024 4 = true := by decide +kernel
private theorem five17028 : run (FastGram.check) 17028 4 = true := by decide +kernel
private theorem five17032 : run (FastGram.check) 17032 4 = true := by decide +kernel
private theorem five17036 : run (FastGram.check) 17036 4 = true := by decide +kernel
private theorem five17040 : run (FastGram.check) 17040 4 = true := by decide +kernel
private theorem five17044 : run (FastGram.check) 17044 4 = true := by decide +kernel
private theorem five17048 : run (FastGram.check) 17048 4 = true := by decide +kernel
private theorem five17052 : run (FastGram.check) 17052 4 = true := by decide +kernel
private theorem five17056 : run (FastGram.check) 17056 4 = true := by decide +kernel
private theorem five17060 : run (FastGram.check) 17060 4 = true := by decide +kernel
private theorem five17064 : run (FastGram.check) 17064 4 = true := by decide +kernel
private theorem five17068 : run (FastGram.check) 17068 4 = true := by decide +kernel
private theorem five17072 : run (FastGram.check) 17072 4 = true := by decide +kernel
private theorem five17076 : run (FastGram.check) 17076 4 = true := by decide +kernel
private theorem five17080 : run (FastGram.check) 17080 4 = true := by decide +kernel
private theorem five17084 : run (FastGram.check) 17084 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 16992 17088 := by
  intro i lo hi
  rw [← FastGram.check_eq]
  exact ((join (join (join (join (sound five16992) (join (sound five16996) (sound five17000))) (join (sound five17004) (join (sound five17008) (sound five17012)))) (join (join (sound five17016) (join (sound five17020) (sound five17024))) (join (sound five17028) (join (sound five17032) (sound five17036))))) (join (join (join (sound five17040) (join (sound five17044) (sound five17048))) (join (sound five17052) (join (sound five17056) (sound five17060)))) (join (join (sound five17064) (join (sound five17068) (sound five17072))) (join (sound five17076) (join (sound five17080) (sound five17084)))))) : Span (FastGram.check) 16992 17088) i lo hi
end TuranK4Minus.ShapeChecks7.B177
