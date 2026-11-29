import TuranK4Minus.JointEval
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.JointShapeChecks7.B142
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five18176 : run (JointEval.check .five) 18176 4 = true := by decide +kernel
private theorem five18180 : run (JointEval.check .five) 18180 4 = true := by decide +kernel
private theorem five18184 : run (JointEval.check .five) 18184 4 = true := by decide +kernel
private theorem five18188 : run (JointEval.check .five) 18188 4 = true := by decide +kernel
private theorem five18192 : run (JointEval.check .five) 18192 4 = true := by decide +kernel
private theorem five18196 : run (JointEval.check .five) 18196 4 = true := by decide +kernel
private theorem five18200 : run (JointEval.check .five) 18200 4 = true := by decide +kernel
private theorem five18204 : run (JointEval.check .five) 18204 4 = true := by decide +kernel
private theorem five18208 : run (JointEval.check .five) 18208 4 = true := by decide +kernel
private theorem five18212 : run (JointEval.check .five) 18212 4 = true := by decide +kernel
private theorem five18216 : run (JointEval.check .five) 18216 4 = true := by decide +kernel
private theorem five18220 : run (JointEval.check .five) 18220 4 = true := by decide +kernel
private theorem five18224 : run (JointEval.check .five) 18224 4 = true := by decide +kernel
private theorem five18228 : run (JointEval.check .five) 18228 4 = true := by decide +kernel
private theorem five18232 : run (JointEval.check .five) 18232 4 = true := by decide +kernel
private theorem five18236 : run (JointEval.check .five) 18236 4 = true := by decide +kernel
private theorem five18240 : run (JointEval.check .five) 18240 4 = true := by decide +kernel
private theorem five18244 : run (JointEval.check .five) 18244 4 = true := by decide +kernel
private theorem five18248 : run (JointEval.check .five) 18248 4 = true := by decide +kernel
private theorem five18252 : run (JointEval.check .five) 18252 4 = true := by decide +kernel
private theorem five18256 : run (JointEval.check .five) 18256 4 = true := by decide +kernel
private theorem five18260 : run (JointEval.check .five) 18260 4 = true := by decide +kernel
private theorem five18264 : run (JointEval.check .five) 18264 4 = true := by decide +kernel
private theorem five18268 : run (JointEval.check .five) 18268 4 = true := by decide +kernel
private theorem five18272 : run (JointEval.check .five) 18272 4 = true := by decide +kernel
private theorem five18276 : run (JointEval.check .five) 18276 4 = true := by decide +kernel
private theorem five18280 : run (JointEval.check .five) 18280 4 = true := by decide +kernel
private theorem five18284 : run (JointEval.check .five) 18284 4 = true := by decide +kernel
private theorem five18288 : run (JointEval.check .five) 18288 4 = true := by decide +kernel
private theorem five18292 : run (JointEval.check .five) 18292 4 = true := by decide +kernel
private theorem five18296 : run (JointEval.check .five) 18296 4 = true := by decide +kernel
private theorem five18300 : run (JointEval.check .five) 18300 4 = true := by decide +kernel
theorem five : Span (JointEval.check .five) 18176 18304 := (join (join (join (join (join (sound five18176) (sound five18180)) (join (sound five18184) (sound five18188))) (join (join (sound five18192) (sound five18196)) (join (sound five18200) (sound five18204)))) (join (join (join (sound five18208) (sound five18212)) (join (sound five18216) (sound five18220))) (join (join (sound five18224) (sound five18228)) (join (sound five18232) (sound five18236))))) (join (join (join (join (sound five18240) (sound five18244)) (join (sound five18248) (sound five18252))) (join (join (sound five18256) (sound five18260)) (join (sound five18264) (sound five18268)))) (join (join (join (sound five18272) (sound five18276)) (join (sound five18280) (sound five18284))) (join (join (sound five18288) (sound five18292)) (join (sound five18296) (sound five18300))))))
end TuranK4Minus.JointShapeChecks7.B142
