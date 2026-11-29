import TuranK4Minus.JointEval
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.JointShapeChecks7.B9
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five1152 : run (JointEval.check .five) 1152 4 = true := by decide +kernel
private theorem five1156 : run (JointEval.check .five) 1156 4 = true := by decide +kernel
private theorem five1160 : run (JointEval.check .five) 1160 4 = true := by decide +kernel
private theorem five1164 : run (JointEval.check .five) 1164 4 = true := by decide +kernel
private theorem five1168 : run (JointEval.check .five) 1168 4 = true := by decide +kernel
private theorem five1172 : run (JointEval.check .five) 1172 4 = true := by decide +kernel
private theorem five1176 : run (JointEval.check .five) 1176 4 = true := by decide +kernel
private theorem five1180 : run (JointEval.check .five) 1180 4 = true := by decide +kernel
private theorem five1184 : run (JointEval.check .five) 1184 4 = true := by decide +kernel
private theorem five1188 : run (JointEval.check .five) 1188 4 = true := by decide +kernel
private theorem five1192 : run (JointEval.check .five) 1192 4 = true := by decide +kernel
private theorem five1196 : run (JointEval.check .five) 1196 4 = true := by decide +kernel
private theorem five1200 : run (JointEval.check .five) 1200 4 = true := by decide +kernel
private theorem five1204 : run (JointEval.check .five) 1204 4 = true := by decide +kernel
private theorem five1208 : run (JointEval.check .five) 1208 4 = true := by decide +kernel
private theorem five1212 : run (JointEval.check .five) 1212 4 = true := by decide +kernel
private theorem five1216 : run (JointEval.check .five) 1216 4 = true := by decide +kernel
private theorem five1220 : run (JointEval.check .five) 1220 4 = true := by decide +kernel
private theorem five1224 : run (JointEval.check .five) 1224 4 = true := by decide +kernel
private theorem five1228 : run (JointEval.check .five) 1228 4 = true := by decide +kernel
private theorem five1232 : run (JointEval.check .five) 1232 4 = true := by decide +kernel
private theorem five1236 : run (JointEval.check .five) 1236 4 = true := by decide +kernel
private theorem five1240 : run (JointEval.check .five) 1240 4 = true := by decide +kernel
private theorem five1244 : run (JointEval.check .five) 1244 4 = true := by decide +kernel
private theorem five1248 : run (JointEval.check .five) 1248 4 = true := by decide +kernel
private theorem five1252 : run (JointEval.check .five) 1252 4 = true := by decide +kernel
private theorem five1256 : run (JointEval.check .five) 1256 4 = true := by decide +kernel
private theorem five1260 : run (JointEval.check .five) 1260 4 = true := by decide +kernel
private theorem five1264 : run (JointEval.check .five) 1264 4 = true := by decide +kernel
private theorem five1268 : run (JointEval.check .five) 1268 4 = true := by decide +kernel
private theorem five1272 : run (JointEval.check .five) 1272 4 = true := by decide +kernel
private theorem five1276 : run (JointEval.check .five) 1276 4 = true := by decide +kernel
theorem five : Span (JointEval.check .five) 1152 1280 := (join (join (join (join (join (sound five1152) (sound five1156)) (join (sound five1160) (sound five1164))) (join (join (sound five1168) (sound five1172)) (join (sound five1176) (sound five1180)))) (join (join (join (sound five1184) (sound five1188)) (join (sound five1192) (sound five1196))) (join (join (sound five1200) (sound five1204)) (join (sound five1208) (sound five1212))))) (join (join (join (join (sound five1216) (sound five1220)) (join (sound five1224) (sound five1228))) (join (join (sound five1232) (sound five1236)) (join (sound five1240) (sound five1244)))) (join (join (join (sound five1248) (sound five1252)) (join (sound five1256) (sound five1260))) (join (join (sound five1264) (sound five1268)) (join (sound five1272) (sound five1276))))))
end TuranK4Minus.JointShapeChecks7.B9
