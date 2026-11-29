import TuranK4Minus.JointEval
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.JointShapeChecks7.B1
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem three128 : run (JointEval.check .three) 128 4 = true := by decide +kernel
private theorem three132 : run (JointEval.check .three) 132 4 = true := by decide +kernel
private theorem three136 : run (JointEval.check .three) 136 4 = true := by decide +kernel
private theorem three140 : run (JointEval.check .three) 140 4 = true := by decide +kernel
private theorem three144 : run (JointEval.check .three) 144 4 = true := by decide +kernel
private theorem three148 : run (JointEval.check .three) 148 4 = true := by decide +kernel
private theorem three152 : run (JointEval.check .three) 152 4 = true := by decide +kernel
private theorem three156 : run (JointEval.check .three) 156 4 = true := by decide +kernel
private theorem three160 : run (JointEval.check .three) 160 4 = true := by decide +kernel
private theorem three164 : run (JointEval.check .three) 164 4 = true := by decide +kernel
private theorem three168 : run (JointEval.check .three) 168 4 = true := by decide +kernel
private theorem three172 : run (JointEval.check .three) 172 4 = true := by decide +kernel
private theorem three176 : run (JointEval.check .three) 176 4 = true := by decide +kernel
private theorem three180 : run (JointEval.check .three) 180 4 = true := by decide +kernel
private theorem three184 : run (JointEval.check .three) 184 4 = true := by decide +kernel
private theorem three188 : run (JointEval.check .three) 188 4 = true := by decide +kernel
private theorem three192 : run (JointEval.check .three) 192 4 = true := by decide +kernel
private theorem three196 : run (JointEval.check .three) 196 4 = true := by decide +kernel
private theorem three200 : run (JointEval.check .three) 200 4 = true := by decide +kernel
private theorem three204 : run (JointEval.check .three) 204 4 = true := by decide +kernel
private theorem three208 : run (JointEval.check .three) 208 4 = true := by decide +kernel
private theorem three212 : run (JointEval.check .three) 212 4 = true := by decide +kernel
private theorem three216 : run (JointEval.check .three) 216 4 = true := by decide +kernel
private theorem three220 : run (JointEval.check .three) 220 4 = true := by decide +kernel
private theorem three224 : run (JointEval.check .three) 224 4 = true := by decide +kernel
private theorem three228 : run (JointEval.check .three) 228 4 = true := by decide +kernel
private theorem three232 : run (JointEval.check .three) 232 4 = true := by decide +kernel
private theorem three236 : run (JointEval.check .three) 236 4 = true := by decide +kernel
private theorem three240 : run (JointEval.check .three) 240 4 = true := by decide +kernel
private theorem three244 : run (JointEval.check .three) 244 4 = true := by decide +kernel
private theorem three248 : run (JointEval.check .three) 248 4 = true := by decide +kernel
private theorem three252 : run (JointEval.check .three) 252 4 = true := by decide +kernel
theorem three : Span (JointEval.check .three) 128 256 := (join (join (join (join (join (sound three128) (sound three132)) (join (sound three136) (sound three140))) (join (join (sound three144) (sound three148)) (join (sound three152) (sound three156)))) (join (join (join (sound three160) (sound three164)) (join (sound three168) (sound three172))) (join (join (sound three176) (sound three180)) (join (sound three184) (sound three188))))) (join (join (join (join (sound three192) (sound three196)) (join (sound three200) (sound three204))) (join (join (sound three208) (sound three212)) (join (sound three216) (sound three220)))) (join (join (join (sound three224) (sound three228)) (join (sound three232) (sound three236))) (join (join (sound three240) (sound three244)) (join (sound three248) (sound three252))))))
private theorem five128 : run (JointEval.check .five) 128 4 = true := by decide +kernel
private theorem five132 : run (JointEval.check .five) 132 4 = true := by decide +kernel
private theorem five136 : run (JointEval.check .five) 136 4 = true := by decide +kernel
private theorem five140 : run (JointEval.check .five) 140 4 = true := by decide +kernel
private theorem five144 : run (JointEval.check .five) 144 4 = true := by decide +kernel
private theorem five148 : run (JointEval.check .five) 148 4 = true := by decide +kernel
private theorem five152 : run (JointEval.check .five) 152 4 = true := by decide +kernel
private theorem five156 : run (JointEval.check .five) 156 4 = true := by decide +kernel
private theorem five160 : run (JointEval.check .five) 160 4 = true := by decide +kernel
private theorem five164 : run (JointEval.check .five) 164 4 = true := by decide +kernel
private theorem five168 : run (JointEval.check .five) 168 4 = true := by decide +kernel
private theorem five172 : run (JointEval.check .five) 172 4 = true := by decide +kernel
private theorem five176 : run (JointEval.check .five) 176 4 = true := by decide +kernel
private theorem five180 : run (JointEval.check .five) 180 4 = true := by decide +kernel
private theorem five184 : run (JointEval.check .five) 184 4 = true := by decide +kernel
private theorem five188 : run (JointEval.check .five) 188 4 = true := by decide +kernel
private theorem five192 : run (JointEval.check .five) 192 4 = true := by decide +kernel
private theorem five196 : run (JointEval.check .five) 196 4 = true := by decide +kernel
private theorem five200 : run (JointEval.check .five) 200 4 = true := by decide +kernel
private theorem five204 : run (JointEval.check .five) 204 4 = true := by decide +kernel
private theorem five208 : run (JointEval.check .five) 208 4 = true := by decide +kernel
private theorem five212 : run (JointEval.check .five) 212 4 = true := by decide +kernel
private theorem five216 : run (JointEval.check .five) 216 4 = true := by decide +kernel
private theorem five220 : run (JointEval.check .five) 220 4 = true := by decide +kernel
private theorem five224 : run (JointEval.check .five) 224 4 = true := by decide +kernel
private theorem five228 : run (JointEval.check .five) 228 4 = true := by decide +kernel
private theorem five232 : run (JointEval.check .five) 232 4 = true := by decide +kernel
private theorem five236 : run (JointEval.check .five) 236 4 = true := by decide +kernel
private theorem five240 : run (JointEval.check .five) 240 4 = true := by decide +kernel
private theorem five244 : run (JointEval.check .five) 244 4 = true := by decide +kernel
private theorem five248 : run (JointEval.check .five) 248 4 = true := by decide +kernel
private theorem five252 : run (JointEval.check .five) 252 4 = true := by decide +kernel
theorem five : Span (JointEval.check .five) 128 256 := (join (join (join (join (join (sound five128) (sound five132)) (join (sound five136) (sound five140))) (join (join (sound five144) (sound five148)) (join (sound five152) (sound five156)))) (join (join (join (sound five160) (sound five164)) (join (sound five168) (sound five172))) (join (join (sound five176) (sound five180)) (join (sound five184) (sound five188))))) (join (join (join (join (sound five192) (sound five196)) (join (sound five200) (sound five204))) (join (join (sound five208) (sound five212)) (join (sound five216) (sound five220)))) (join (join (join (sound five224) (sound five228)) (join (sound five232) (sound five236))) (join (join (sound five240) (sound five244)) (join (sound five248) (sound five252))))))
private theorem degree128 : run (JointEval.check .degree) 128 4 = true := by decide +kernel
private theorem degree132 : run (JointEval.check .degree) 132 4 = true := by decide +kernel
private theorem degree136 : run (JointEval.check .degree) 136 4 = true := by decide +kernel
private theorem degree140 : run (JointEval.check .degree) 140 4 = true := by decide +kernel
private theorem degree144 : run (JointEval.check .degree) 144 4 = true := by decide +kernel
private theorem degree148 : run (JointEval.check .degree) 148 2 = true := by decide +kernel
theorem degree : Span (JointEval.check .degree) 128 150 := (join (join (sound degree128) (join (sound degree132) (sound degree136))) (join (sound degree140) (join (sound degree144) (sound degree148))))
end TuranK4Minus.JointShapeChecks7.B1
