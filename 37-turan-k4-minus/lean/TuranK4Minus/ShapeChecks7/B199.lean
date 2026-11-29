import TuranK4Minus.FastGram
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B199
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five19104 : run (FastGram.check) 19104 4 = true := by decide +kernel
private theorem five19108 : run (FastGram.check) 19108 4 = true := by decide +kernel
private theorem five19112 : run (FastGram.check) 19112 4 = true := by decide +kernel
private theorem five19116 : run (FastGram.check) 19116 4 = true := by decide +kernel
private theorem five19120 : run (FastGram.check) 19120 4 = true := by decide +kernel
private theorem five19124 : run (FastGram.check) 19124 4 = true := by decide +kernel
private theorem five19128 : run (FastGram.check) 19128 4 = true := by decide +kernel
private theorem five19132 : run (FastGram.check) 19132 4 = true := by decide +kernel
private theorem five19136 : run (FastGram.check) 19136 4 = true := by decide +kernel
private theorem five19140 : run (FastGram.check) 19140 4 = true := by decide +kernel
private theorem five19144 : run (FastGram.check) 19144 4 = true := by decide +kernel
private theorem five19148 : run (FastGram.check) 19148 4 = true := by decide +kernel
private theorem five19152 : run (FastGram.check) 19152 4 = true := by decide +kernel
private theorem five19156 : run (FastGram.check) 19156 4 = true := by decide +kernel
private theorem five19160 : run (FastGram.check) 19160 4 = true := by decide +kernel
private theorem five19164 : run (FastGram.check) 19164 4 = true := by decide +kernel
private theorem five19168 : run (FastGram.check) 19168 4 = true := by decide +kernel
private theorem five19172 : run (FastGram.check) 19172 4 = true := by decide +kernel
private theorem five19176 : run (FastGram.check) 19176 4 = true := by decide +kernel
private theorem five19180 : run (FastGram.check) 19180 4 = true := by decide +kernel
private theorem five19184 : run (FastGram.check) 19184 4 = true := by decide +kernel
private theorem five19188 : run (FastGram.check) 19188 4 = true := by decide +kernel
private theorem five19192 : run (FastGram.check) 19192 4 = true := by decide +kernel
private theorem five19196 : run (FastGram.check) 19196 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 19104 19200 := by
  intro i lo hi
  rw [← FastGram.check_eq]
  exact ((join (join (join (join (sound five19104) (join (sound five19108) (sound five19112))) (join (sound five19116) (join (sound five19120) (sound five19124)))) (join (join (sound five19128) (join (sound five19132) (sound five19136))) (join (sound five19140) (join (sound five19144) (sound five19148))))) (join (join (join (sound five19152) (join (sound five19156) (sound five19160))) (join (sound five19164) (join (sound five19168) (sound five19172)))) (join (join (sound five19176) (join (sound five19180) (sound five19184))) (join (sound five19188) (join (sound five19192) (sound five19196)))))) : Span (FastGram.check) 19104 19200) i lo hi
end TuranK4Minus.ShapeChecks7.B199
