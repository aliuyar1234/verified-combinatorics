import TuranK4Minus.FastGram
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B105
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five10080 : run (FastGram.check) 10080 4 = true := by decide +kernel
private theorem five10084 : run (FastGram.check) 10084 4 = true := by decide +kernel
private theorem five10088 : run (FastGram.check) 10088 4 = true := by decide +kernel
private theorem five10092 : run (FastGram.check) 10092 4 = true := by decide +kernel
private theorem five10096 : run (FastGram.check) 10096 4 = true := by decide +kernel
private theorem five10100 : run (FastGram.check) 10100 4 = true := by decide +kernel
private theorem five10104 : run (FastGram.check) 10104 4 = true := by decide +kernel
private theorem five10108 : run (FastGram.check) 10108 4 = true := by decide +kernel
private theorem five10112 : run (FastGram.check) 10112 4 = true := by decide +kernel
private theorem five10116 : run (FastGram.check) 10116 4 = true := by decide +kernel
private theorem five10120 : run (FastGram.check) 10120 4 = true := by decide +kernel
private theorem five10124 : run (FastGram.check) 10124 4 = true := by decide +kernel
private theorem five10128 : run (FastGram.check) 10128 4 = true := by decide +kernel
private theorem five10132 : run (FastGram.check) 10132 4 = true := by decide +kernel
private theorem five10136 : run (FastGram.check) 10136 4 = true := by decide +kernel
private theorem five10140 : run (FastGram.check) 10140 4 = true := by decide +kernel
private theorem five10144 : run (FastGram.check) 10144 4 = true := by decide +kernel
private theorem five10148 : run (FastGram.check) 10148 4 = true := by decide +kernel
private theorem five10152 : run (FastGram.check) 10152 4 = true := by decide +kernel
private theorem five10156 : run (FastGram.check) 10156 4 = true := by decide +kernel
private theorem five10160 : run (FastGram.check) 10160 4 = true := by decide +kernel
private theorem five10164 : run (FastGram.check) 10164 4 = true := by decide +kernel
private theorem five10168 : run (FastGram.check) 10168 4 = true := by decide +kernel
private theorem five10172 : run (FastGram.check) 10172 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 10080 10176 := by
  intro i lo hi
  rw [← FastGram.check_eq]
  exact ((join (join (join (join (sound five10080) (join (sound five10084) (sound five10088))) (join (sound five10092) (join (sound five10096) (sound five10100)))) (join (join (sound five10104) (join (sound five10108) (sound five10112))) (join (sound five10116) (join (sound five10120) (sound five10124))))) (join (join (join (sound five10128) (join (sound five10132) (sound five10136))) (join (sound five10140) (join (sound five10144) (sound five10148)))) (join (join (sound five10152) (join (sound five10156) (sound five10160))) (join (sound five10164) (join (sound five10168) (sound five10172)))))) : Span (FastGram.check) 10080 10176) i lo hi
end TuranK4Minus.ShapeChecks7.B105
