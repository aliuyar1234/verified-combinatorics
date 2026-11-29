import TuranK4Minus.ShapeKernel
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B2
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem three192 : run (fastShapeOK .three) 192 4 = true := by decide +kernel
private theorem three196 : run (fastShapeOK .three) 196 4 = true := by decide +kernel
private theorem three200 : run (fastShapeOK .three) 200 4 = true := by decide +kernel
private theorem three204 : run (fastShapeOK .three) 204 4 = true := by decide +kernel
private theorem three208 : run (fastShapeOK .three) 208 4 = true := by decide +kernel
private theorem three212 : run (fastShapeOK .three) 212 4 = true := by decide +kernel
private theorem three216 : run (fastShapeOK .three) 216 4 = true := by decide +kernel
private theorem three220 : run (fastShapeOK .three) 220 4 = true := by decide +kernel
private theorem three224 : run (fastShapeOK .three) 224 4 = true := by decide +kernel
private theorem three228 : run (fastShapeOK .three) 228 4 = true := by decide +kernel
private theorem three232 : run (fastShapeOK .three) 232 4 = true := by decide +kernel
private theorem three236 : run (fastShapeOK .three) 236 4 = true := by decide +kernel
private theorem three240 : run (fastShapeOK .three) 240 4 = true := by decide +kernel
private theorem three244 : run (fastShapeOK .three) 244 4 = true := by decide +kernel
private theorem three248 : run (fastShapeOK .three) 248 4 = true := by decide +kernel
private theorem three252 : run (fastShapeOK .three) 252 4 = true := by decide +kernel
private theorem three256 : run (fastShapeOK .three) 256 4 = true := by decide +kernel
private theorem three260 : run (fastShapeOK .three) 260 4 = true := by decide +kernel
private theorem three264 : run (fastShapeOK .three) 264 4 = true := by decide +kernel
private theorem three268 : run (fastShapeOK .three) 268 4 = true := by decide +kernel
private theorem three272 : run (fastShapeOK .three) 272 4 = true := by decide +kernel
private theorem three276 : run (fastShapeOK .three) 276 4 = true := by decide +kernel
private theorem three280 : run (fastShapeOK .three) 280 4 = true := by decide +kernel
private theorem three284 : run (fastShapeOK .three) 284 4 = true := by decide +kernel
theorem three : Span (fastShapeOK .three) 192 288 := (join (join (join (join (sound three192) (join (sound three196) (sound three200))) (join (sound three204) (join (sound three208) (sound three212)))) (join (join (sound three216) (join (sound three220) (sound three224))) (join (sound three228) (join (sound three232) (sound three236))))) (join (join (join (sound three240) (join (sound three244) (sound three248))) (join (sound three252) (join (sound three256) (sound three260)))) (join (join (sound three264) (join (sound three268) (sound three272))) (join (sound three276) (join (sound three280) (sound three284))))))
private theorem five192 : run (fastShapeOK .five) 192 4 = true := by decide +kernel
private theorem five196 : run (fastShapeOK .five) 196 4 = true := by decide +kernel
private theorem five200 : run (fastShapeOK .five) 200 4 = true := by decide +kernel
private theorem five204 : run (fastShapeOK .five) 204 4 = true := by decide +kernel
private theorem five208 : run (fastShapeOK .five) 208 4 = true := by decide +kernel
private theorem five212 : run (fastShapeOK .five) 212 4 = true := by decide +kernel
private theorem five216 : run (fastShapeOK .five) 216 4 = true := by decide +kernel
private theorem five220 : run (fastShapeOK .five) 220 4 = true := by decide +kernel
private theorem five224 : run (fastShapeOK .five) 224 4 = true := by decide +kernel
private theorem five228 : run (fastShapeOK .five) 228 4 = true := by decide +kernel
private theorem five232 : run (fastShapeOK .five) 232 4 = true := by decide +kernel
private theorem five236 : run (fastShapeOK .five) 236 4 = true := by decide +kernel
private theorem five240 : run (fastShapeOK .five) 240 4 = true := by decide +kernel
private theorem five244 : run (fastShapeOK .five) 244 4 = true := by decide +kernel
private theorem five248 : run (fastShapeOK .five) 248 4 = true := by decide +kernel
private theorem five252 : run (fastShapeOK .five) 252 4 = true := by decide +kernel
private theorem five256 : run (fastShapeOK .five) 256 4 = true := by decide +kernel
private theorem five260 : run (fastShapeOK .five) 260 4 = true := by decide +kernel
private theorem five264 : run (fastShapeOK .five) 264 4 = true := by decide +kernel
private theorem five268 : run (fastShapeOK .five) 268 4 = true := by decide +kernel
private theorem five272 : run (fastShapeOK .five) 272 4 = true := by decide +kernel
private theorem five276 : run (fastShapeOK .five) 276 4 = true := by decide +kernel
private theorem five280 : run (fastShapeOK .five) 280 4 = true := by decide +kernel
private theorem five284 : run (fastShapeOK .five) 284 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 192 288 := (join (join (join (join (sound five192) (join (sound five196) (sound five200))) (join (sound five204) (join (sound five208) (sound five212)))) (join (join (sound five216) (join (sound five220) (sound five224))) (join (sound five228) (join (sound five232) (sound five236))))) (join (join (join (sound five240) (join (sound five244) (sound five248))) (join (sound five252) (join (sound five256) (sound five260)))) (join (join (sound five264) (join (sound five268) (sound five272))) (join (sound five276) (join (sound five280) (sound five284))))))
end TuranK4Minus.ShapeChecks7.B2
