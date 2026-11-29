import TuranK4Minus.FastFive
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B85
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five8160 : run (FastFive.check .five) 8160 4 = true := by decide +kernel
private theorem five8164 : run (FastFive.check .five) 8164 4 = true := by decide +kernel
private theorem five8168 : run (FastFive.check .five) 8168 4 = true := by decide +kernel
private theorem five8172 : run (FastFive.check .five) 8172 4 = true := by decide +kernel
private theorem five8176 : run (FastFive.check .five) 8176 4 = true := by decide +kernel
private theorem five8180 : run (FastFive.check .five) 8180 4 = true := by decide +kernel
private theorem five8184 : run (FastFive.check .five) 8184 4 = true := by decide +kernel
private theorem five8188 : run (FastFive.check .five) 8188 4 = true := by decide +kernel
private theorem five8192 : run (FastFive.check .five) 8192 4 = true := by decide +kernel
private theorem five8196 : run (FastFive.check .five) 8196 4 = true := by decide +kernel
private theorem five8200 : run (FastFive.check .five) 8200 4 = true := by decide +kernel
private theorem five8204 : run (FastFive.check .five) 8204 4 = true := by decide +kernel
private theorem five8208 : run (FastFive.check .five) 8208 4 = true := by decide +kernel
private theorem five8212 : run (FastFive.check .five) 8212 4 = true := by decide +kernel
private theorem five8216 : run (FastFive.check .five) 8216 4 = true := by decide +kernel
private theorem five8220 : run (FastFive.check .five) 8220 4 = true := by decide +kernel
private theorem five8224 : run (FastFive.check .five) 8224 4 = true := by decide +kernel
private theorem five8228 : run (FastFive.check .five) 8228 4 = true := by decide +kernel
private theorem five8232 : run (FastFive.check .five) 8232 4 = true := by decide +kernel
private theorem five8236 : run (FastFive.check .five) 8236 4 = true := by decide +kernel
private theorem five8240 : run (FastFive.check .five) 8240 4 = true := by decide +kernel
private theorem five8244 : run (FastFive.check .five) 8244 4 = true := by decide +kernel
private theorem five8248 : run (FastFive.check .five) 8248 4 = true := by decide +kernel
private theorem five8252 : run (FastFive.check .five) 8252 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 8160 8256 := by
  intro i lo hi
  rw [← FastFive.check_eq]
  exact ((join (join (join (join (sound five8160) (join (sound five8164) (sound five8168))) (join (sound five8172) (join (sound five8176) (sound five8180)))) (join (join (sound five8184) (join (sound five8188) (sound five8192))) (join (sound five8196) (join (sound five8200) (sound five8204))))) (join (join (join (sound five8208) (join (sound five8212) (sound five8216))) (join (sound five8220) (join (sound five8224) (sound five8228)))) (join (join (sound five8232) (join (sound five8236) (sound five8240))) (join (sound five8244) (join (sound five8248) (sound five8252)))))) : Span (FastFive.check .five) 8160 8256) i lo hi
end TuranK4Minus.ShapeChecks7.B85
