import TuranK4Minus.FastGram
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B157
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five15072 : run (FastGram.check) 15072 4 = true := by decide +kernel
private theorem five15076 : run (FastGram.check) 15076 4 = true := by decide +kernel
private theorem five15080 : run (FastGram.check) 15080 4 = true := by decide +kernel
private theorem five15084 : run (FastGram.check) 15084 4 = true := by decide +kernel
private theorem five15088 : run (FastGram.check) 15088 4 = true := by decide +kernel
private theorem five15092 : run (FastGram.check) 15092 4 = true := by decide +kernel
private theorem five15096 : run (FastGram.check) 15096 4 = true := by decide +kernel
private theorem five15100 : run (FastGram.check) 15100 4 = true := by decide +kernel
private theorem five15104 : run (FastGram.check) 15104 4 = true := by decide +kernel
private theorem five15108 : run (FastGram.check) 15108 4 = true := by decide +kernel
private theorem five15112 : run (FastGram.check) 15112 4 = true := by decide +kernel
private theorem five15116 : run (FastGram.check) 15116 4 = true := by decide +kernel
private theorem five15120 : run (FastGram.check) 15120 4 = true := by decide +kernel
private theorem five15124 : run (FastGram.check) 15124 4 = true := by decide +kernel
private theorem five15128 : run (FastGram.check) 15128 4 = true := by decide +kernel
private theorem five15132 : run (FastGram.check) 15132 4 = true := by decide +kernel
private theorem five15136 : run (FastGram.check) 15136 4 = true := by decide +kernel
private theorem five15140 : run (FastGram.check) 15140 4 = true := by decide +kernel
private theorem five15144 : run (FastGram.check) 15144 4 = true := by decide +kernel
private theorem five15148 : run (FastGram.check) 15148 4 = true := by decide +kernel
private theorem five15152 : run (FastGram.check) 15152 4 = true := by decide +kernel
private theorem five15156 : run (FastGram.check) 15156 4 = true := by decide +kernel
private theorem five15160 : run (FastGram.check) 15160 4 = true := by decide +kernel
private theorem five15164 : run (FastGram.check) 15164 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 15072 15168 := by
  intro i lo hi
  rw [← FastGram.check_eq]
  exact ((join (join (join (join (sound five15072) (join (sound five15076) (sound five15080))) (join (sound five15084) (join (sound five15088) (sound five15092)))) (join (join (sound five15096) (join (sound five15100) (sound five15104))) (join (sound five15108) (join (sound five15112) (sound five15116))))) (join (join (join (sound five15120) (join (sound five15124) (sound five15128))) (join (sound five15132) (join (sound five15136) (sound five15140)))) (join (join (sound five15144) (join (sound five15148) (sound five15152))) (join (sound five15156) (join (sound five15160) (sound five15164)))))) : Span (FastGram.check) 15072 15168) i lo hi
end TuranK4Minus.ShapeChecks7.B157
