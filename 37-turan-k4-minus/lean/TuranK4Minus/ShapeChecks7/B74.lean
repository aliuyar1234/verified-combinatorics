import TuranK4Minus.FastFive
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B74
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five7104 : run (FastFive.check .five) 7104 4 = true := by decide +kernel
private theorem five7108 : run (FastFive.check .five) 7108 4 = true := by decide +kernel
private theorem five7112 : run (FastFive.check .five) 7112 4 = true := by decide +kernel
private theorem five7116 : run (FastFive.check .five) 7116 4 = true := by decide +kernel
private theorem five7120 : run (FastFive.check .five) 7120 4 = true := by decide +kernel
private theorem five7124 : run (FastFive.check .five) 7124 4 = true := by decide +kernel
private theorem five7128 : run (FastFive.check .five) 7128 4 = true := by decide +kernel
private theorem five7132 : run (FastFive.check .five) 7132 4 = true := by decide +kernel
private theorem five7136 : run (FastFive.check .five) 7136 4 = true := by decide +kernel
private theorem five7140 : run (FastFive.check .five) 7140 4 = true := by decide +kernel
private theorem five7144 : run (FastFive.check .five) 7144 4 = true := by decide +kernel
private theorem five7148 : run (FastFive.check .five) 7148 4 = true := by decide +kernel
private theorem five7152 : run (FastFive.check .five) 7152 4 = true := by decide +kernel
private theorem five7156 : run (FastFive.check .five) 7156 4 = true := by decide +kernel
private theorem five7160 : run (FastFive.check .five) 7160 4 = true := by decide +kernel
private theorem five7164 : run (FastFive.check .five) 7164 4 = true := by decide +kernel
private theorem five7168 : run (FastFive.check .five) 7168 4 = true := by decide +kernel
private theorem five7172 : run (FastFive.check .five) 7172 4 = true := by decide +kernel
private theorem five7176 : run (FastFive.check .five) 7176 4 = true := by decide +kernel
private theorem five7180 : run (FastFive.check .five) 7180 4 = true := by decide +kernel
private theorem five7184 : run (FastFive.check .five) 7184 4 = true := by decide +kernel
private theorem five7188 : run (FastFive.check .five) 7188 4 = true := by decide +kernel
private theorem five7192 : run (FastFive.check .five) 7192 4 = true := by decide +kernel
private theorem five7196 : run (FastFive.check .five) 7196 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 7104 7200 := by
  intro i lo hi
  rw [← FastFive.check_eq]
  exact ((join (join (join (join (sound five7104) (join (sound five7108) (sound five7112))) (join (sound five7116) (join (sound five7120) (sound five7124)))) (join (join (sound five7128) (join (sound five7132) (sound five7136))) (join (sound five7140) (join (sound five7144) (sound five7148))))) (join (join (join (sound five7152) (join (sound five7156) (sound five7160))) (join (sound five7164) (join (sound five7168) (sound five7172)))) (join (join (sound five7176) (join (sound five7180) (sound five7184))) (join (sound five7188) (join (sound five7192) (sound five7196)))))) : Span (FastFive.check .five) 7104 7200) i lo hi
end TuranK4Minus.ShapeChecks7.B74
