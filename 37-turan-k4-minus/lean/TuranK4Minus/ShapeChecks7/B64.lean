import TuranK4Minus.FastFive
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B64
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five6144 : run (FastFive.check .five) 6144 4 = true := by decide +kernel
private theorem five6148 : run (FastFive.check .five) 6148 4 = true := by decide +kernel
private theorem five6152 : run (FastFive.check .five) 6152 4 = true := by decide +kernel
private theorem five6156 : run (FastFive.check .five) 6156 4 = true := by decide +kernel
private theorem five6160 : run (FastFive.check .five) 6160 4 = true := by decide +kernel
private theorem five6164 : run (FastFive.check .five) 6164 4 = true := by decide +kernel
private theorem five6168 : run (FastFive.check .five) 6168 4 = true := by decide +kernel
private theorem five6172 : run (FastFive.check .five) 6172 4 = true := by decide +kernel
private theorem five6176 : run (FastFive.check .five) 6176 4 = true := by decide +kernel
private theorem five6180 : run (FastFive.check .five) 6180 4 = true := by decide +kernel
private theorem five6184 : run (FastFive.check .five) 6184 4 = true := by decide +kernel
private theorem five6188 : run (FastFive.check .five) 6188 4 = true := by decide +kernel
private theorem five6192 : run (FastFive.check .five) 6192 4 = true := by decide +kernel
private theorem five6196 : run (FastFive.check .five) 6196 4 = true := by decide +kernel
private theorem five6200 : run (FastFive.check .five) 6200 4 = true := by decide +kernel
private theorem five6204 : run (FastFive.check .five) 6204 4 = true := by decide +kernel
private theorem five6208 : run (FastFive.check .five) 6208 4 = true := by decide +kernel
private theorem five6212 : run (FastFive.check .five) 6212 4 = true := by decide +kernel
private theorem five6216 : run (FastFive.check .five) 6216 4 = true := by decide +kernel
private theorem five6220 : run (FastFive.check .five) 6220 4 = true := by decide +kernel
private theorem five6224 : run (FastFive.check .five) 6224 4 = true := by decide +kernel
private theorem five6228 : run (FastFive.check .five) 6228 4 = true := by decide +kernel
private theorem five6232 : run (FastFive.check .five) 6232 4 = true := by decide +kernel
private theorem five6236 : run (FastFive.check .five) 6236 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 6144 6240 := by
  intro i lo hi
  rw [← FastFive.check_eq]
  exact ((join (join (join (join (sound five6144) (join (sound five6148) (sound five6152))) (join (sound five6156) (join (sound five6160) (sound five6164)))) (join (join (sound five6168) (join (sound five6172) (sound five6176))) (join (sound five6180) (join (sound five6184) (sound five6188))))) (join (join (join (sound five6192) (join (sound five6196) (sound five6200))) (join (sound five6204) (join (sound five6208) (sound five6212)))) (join (join (sound five6216) (join (sound five6220) (sound five6224))) (join (sound five6228) (join (sound five6232) (sound five6236)))))) : Span (FastFive.check .five) 6144 6240) i lo hi
end TuranK4Minus.ShapeChecks7.B64
