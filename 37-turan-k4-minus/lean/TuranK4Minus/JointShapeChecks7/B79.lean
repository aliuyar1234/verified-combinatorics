import TuranK4Minus.JointEval
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.JointShapeChecks7.B79
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five10112 : run (JointEval.check .five) 10112 4 = true := by decide +kernel
private theorem five10116 : run (JointEval.check .five) 10116 4 = true := by decide +kernel
private theorem five10120 : run (JointEval.check .five) 10120 4 = true := by decide +kernel
private theorem five10124 : run (JointEval.check .five) 10124 4 = true := by decide +kernel
private theorem five10128 : run (JointEval.check .five) 10128 4 = true := by decide +kernel
private theorem five10132 : run (JointEval.check .five) 10132 4 = true := by decide +kernel
private theorem five10136 : run (JointEval.check .five) 10136 4 = true := by decide +kernel
private theorem five10140 : run (JointEval.check .five) 10140 4 = true := by decide +kernel
private theorem five10144 : run (JointEval.check .five) 10144 4 = true := by decide +kernel
private theorem five10148 : run (JointEval.check .five) 10148 4 = true := by decide +kernel
private theorem five10152 : run (JointEval.check .five) 10152 4 = true := by decide +kernel
private theorem five10156 : run (JointEval.check .five) 10156 4 = true := by decide +kernel
private theorem five10160 : run (JointEval.check .five) 10160 4 = true := by decide +kernel
private theorem five10164 : run (JointEval.check .five) 10164 4 = true := by decide +kernel
private theorem five10168 : run (JointEval.check .five) 10168 4 = true := by decide +kernel
private theorem five10172 : run (JointEval.check .five) 10172 4 = true := by decide +kernel
private theorem five10176 : run (JointEval.check .five) 10176 4 = true := by decide +kernel
private theorem five10180 : run (JointEval.check .five) 10180 4 = true := by decide +kernel
private theorem five10184 : run (JointEval.check .five) 10184 4 = true := by decide +kernel
private theorem five10188 : run (JointEval.check .five) 10188 4 = true := by decide +kernel
private theorem five10192 : run (JointEval.check .five) 10192 4 = true := by decide +kernel
private theorem five10196 : run (JointEval.check .five) 10196 4 = true := by decide +kernel
private theorem five10200 : run (JointEval.check .five) 10200 4 = true := by decide +kernel
private theorem five10204 : run (JointEval.check .five) 10204 4 = true := by decide +kernel
private theorem five10208 : run (JointEval.check .five) 10208 4 = true := by decide +kernel
private theorem five10212 : run (JointEval.check .five) 10212 4 = true := by decide +kernel
private theorem five10216 : run (JointEval.check .five) 10216 4 = true := by decide +kernel
private theorem five10220 : run (JointEval.check .five) 10220 4 = true := by decide +kernel
private theorem five10224 : run (JointEval.check .five) 10224 4 = true := by decide +kernel
private theorem five10228 : run (JointEval.check .five) 10228 4 = true := by decide +kernel
private theorem five10232 : run (JointEval.check .five) 10232 4 = true := by decide +kernel
private theorem five10236 : run (JointEval.check .five) 10236 4 = true := by decide +kernel
theorem five : Span (JointEval.check .five) 10112 10240 := (join (join (join (join (join (sound five10112) (sound five10116)) (join (sound five10120) (sound five10124))) (join (join (sound five10128) (sound five10132)) (join (sound five10136) (sound five10140)))) (join (join (join (sound five10144) (sound five10148)) (join (sound five10152) (sound five10156))) (join (join (sound five10160) (sound five10164)) (join (sound five10168) (sound five10172))))) (join (join (join (join (sound five10176) (sound five10180)) (join (sound five10184) (sound five10188))) (join (join (sound five10192) (sound five10196)) (join (sound five10200) (sound five10204)))) (join (join (join (sound five10208) (sound five10212)) (join (sound five10216) (sound five10220))) (join (join (sound five10224) (sound five10228)) (join (sound five10232) (sound five10236))))))
end TuranK4Minus.JointShapeChecks7.B79
