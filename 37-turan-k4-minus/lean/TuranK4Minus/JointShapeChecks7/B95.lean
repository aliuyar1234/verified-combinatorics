import TuranK4Minus.JointEval
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.JointShapeChecks7.B95
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five12160 : run (JointEval.check .five) 12160 4 = true := by decide +kernel
private theorem five12164 : run (JointEval.check .five) 12164 4 = true := by decide +kernel
private theorem five12168 : run (JointEval.check .five) 12168 4 = true := by decide +kernel
private theorem five12172 : run (JointEval.check .five) 12172 4 = true := by decide +kernel
private theorem five12176 : run (JointEval.check .five) 12176 4 = true := by decide +kernel
private theorem five12180 : run (JointEval.check .five) 12180 4 = true := by decide +kernel
private theorem five12184 : run (JointEval.check .five) 12184 4 = true := by decide +kernel
private theorem five12188 : run (JointEval.check .five) 12188 4 = true := by decide +kernel
private theorem five12192 : run (JointEval.check .five) 12192 4 = true := by decide +kernel
private theorem five12196 : run (JointEval.check .five) 12196 4 = true := by decide +kernel
private theorem five12200 : run (JointEval.check .five) 12200 4 = true := by decide +kernel
private theorem five12204 : run (JointEval.check .five) 12204 4 = true := by decide +kernel
private theorem five12208 : run (JointEval.check .five) 12208 4 = true := by decide +kernel
private theorem five12212 : run (JointEval.check .five) 12212 4 = true := by decide +kernel
private theorem five12216 : run (JointEval.check .five) 12216 4 = true := by decide +kernel
private theorem five12220 : run (JointEval.check .five) 12220 4 = true := by decide +kernel
private theorem five12224 : run (JointEval.check .five) 12224 4 = true := by decide +kernel
private theorem five12228 : run (JointEval.check .five) 12228 4 = true := by decide +kernel
private theorem five12232 : run (JointEval.check .five) 12232 4 = true := by decide +kernel
private theorem five12236 : run (JointEval.check .five) 12236 4 = true := by decide +kernel
private theorem five12240 : run (JointEval.check .five) 12240 4 = true := by decide +kernel
private theorem five12244 : run (JointEval.check .five) 12244 4 = true := by decide +kernel
private theorem five12248 : run (JointEval.check .five) 12248 4 = true := by decide +kernel
private theorem five12252 : run (JointEval.check .five) 12252 4 = true := by decide +kernel
private theorem five12256 : run (JointEval.check .five) 12256 4 = true := by decide +kernel
private theorem five12260 : run (JointEval.check .five) 12260 4 = true := by decide +kernel
private theorem five12264 : run (JointEval.check .five) 12264 4 = true := by decide +kernel
private theorem five12268 : run (JointEval.check .five) 12268 4 = true := by decide +kernel
private theorem five12272 : run (JointEval.check .five) 12272 4 = true := by decide +kernel
private theorem five12276 : run (JointEval.check .five) 12276 4 = true := by decide +kernel
private theorem five12280 : run (JointEval.check .five) 12280 4 = true := by decide +kernel
private theorem five12284 : run (JointEval.check .five) 12284 4 = true := by decide +kernel
theorem five : Span (JointEval.check .five) 12160 12288 := (join (join (join (join (join (sound five12160) (sound five12164)) (join (sound five12168) (sound five12172))) (join (join (sound five12176) (sound five12180)) (join (sound five12184) (sound five12188)))) (join (join (join (sound five12192) (sound five12196)) (join (sound five12200) (sound five12204))) (join (join (sound five12208) (sound five12212)) (join (sound five12216) (sound five12220))))) (join (join (join (join (sound five12224) (sound five12228)) (join (sound five12232) (sound five12236))) (join (join (sound five12240) (sound five12244)) (join (sound five12248) (sound five12252)))) (join (join (join (sound five12256) (sound five12260)) (join (sound five12264) (sound five12268))) (join (join (sound five12272) (sound five12276)) (join (sound five12280) (sound five12284))))))
end TuranK4Minus.JointShapeChecks7.B95
