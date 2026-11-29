import TuranK4Minus.FastGram
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B209
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five20064 : run (FastGram.check) 20064 4 = true := by decide +kernel
private theorem five20068 : run (FastGram.check) 20068 4 = true := by decide +kernel
private theorem five20072 : run (FastGram.check) 20072 4 = true := by decide +kernel
private theorem five20076 : run (FastGram.check) 20076 4 = true := by decide +kernel
private theorem five20080 : run (FastGram.check) 20080 4 = true := by decide +kernel
private theorem five20084 : run (FastGram.check) 20084 4 = true := by decide +kernel
private theorem five20088 : run (FastGram.check) 20088 4 = true := by decide +kernel
private theorem five20092 : run (FastGram.check) 20092 4 = true := by decide +kernel
private theorem five20096 : run (FastGram.check) 20096 4 = true := by decide +kernel
private theorem five20100 : run (FastGram.check) 20100 4 = true := by decide +kernel
private theorem five20104 : run (FastGram.check) 20104 4 = true := by decide +kernel
private theorem five20108 : run (FastGram.check) 20108 4 = true := by decide +kernel
private theorem five20112 : run (FastGram.check) 20112 4 = true := by decide +kernel
private theorem five20116 : run (FastGram.check) 20116 4 = true := by decide +kernel
private theorem five20120 : run (FastGram.check) 20120 4 = true := by decide +kernel
private theorem five20124 : run (FastGram.check) 20124 4 = true := by decide +kernel
private theorem five20128 : run (FastGram.check) 20128 4 = true := by decide +kernel
private theorem five20132 : run (FastGram.check) 20132 4 = true := by decide +kernel
private theorem five20136 : run (FastGram.check) 20136 4 = true := by decide +kernel
private theorem five20140 : run (FastGram.check) 20140 4 = true := by decide +kernel
private theorem five20144 : run (FastGram.check) 20144 4 = true := by decide +kernel
private theorem five20148 : run (FastGram.check) 20148 4 = true := by decide +kernel
private theorem five20152 : run (FastGram.check) 20152 4 = true := by decide +kernel
private theorem five20156 : run (FastGram.check) 20156 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 20064 20160 := by
  intro i lo hi
  rw [← FastGram.check_eq]
  exact ((join (join (join (join (sound five20064) (join (sound five20068) (sound five20072))) (join (sound five20076) (join (sound five20080) (sound five20084)))) (join (join (sound five20088) (join (sound five20092) (sound five20096))) (join (sound five20100) (join (sound five20104) (sound five20108))))) (join (join (join (sound five20112) (join (sound five20116) (sound five20120))) (join (sound five20124) (join (sound five20128) (sound five20132)))) (join (join (sound five20136) (join (sound five20140) (sound five20144))) (join (sound five20148) (join (sound five20152) (sound five20156)))))) : Span (FastGram.check) 20064 20160) i lo hi
end TuranK4Minus.ShapeChecks7.B209
