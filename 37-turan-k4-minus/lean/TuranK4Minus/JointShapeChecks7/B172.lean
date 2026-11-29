import TuranK4Minus.JointEval
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.JointShapeChecks7.B172
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five22016 : run (JointEval.check .five) 22016 4 = true := by decide +kernel
private theorem five22020 : run (JointEval.check .five) 22020 4 = true := by decide +kernel
private theorem five22024 : run (JointEval.check .five) 22024 4 = true := by decide +kernel
private theorem five22028 : run (JointEval.check .five) 22028 4 = true := by decide +kernel
private theorem five22032 : run (JointEval.check .five) 22032 4 = true := by decide +kernel
private theorem five22036 : run (JointEval.check .five) 22036 4 = true := by decide +kernel
private theorem five22040 : run (JointEval.check .five) 22040 4 = true := by decide +kernel
private theorem five22044 : run (JointEval.check .five) 22044 4 = true := by decide +kernel
private theorem five22048 : run (JointEval.check .five) 22048 4 = true := by decide +kernel
private theorem five22052 : run (JointEval.check .five) 22052 4 = true := by decide +kernel
private theorem five22056 : run (JointEval.check .five) 22056 4 = true := by decide +kernel
private theorem five22060 : run (JointEval.check .five) 22060 4 = true := by decide +kernel
private theorem five22064 : run (JointEval.check .five) 22064 4 = true := by decide +kernel
private theorem five22068 : run (JointEval.check .five) 22068 4 = true := by decide +kernel
private theorem five22072 : run (JointEval.check .five) 22072 4 = true := by decide +kernel
private theorem five22076 : run (JointEval.check .five) 22076 4 = true := by decide +kernel
private theorem five22080 : run (JointEval.check .five) 22080 4 = true := by decide +kernel
private theorem five22084 : run (JointEval.check .five) 22084 4 = true := by decide +kernel
private theorem five22088 : run (JointEval.check .five) 22088 4 = true := by decide +kernel
private theorem five22092 : run (JointEval.check .five) 22092 4 = true := by decide +kernel
private theorem five22096 : run (JointEval.check .five) 22096 4 = true := by decide +kernel
private theorem five22100 : run (JointEval.check .five) 22100 4 = true := by decide +kernel
private theorem five22104 : run (JointEval.check .five) 22104 4 = true := by decide +kernel
private theorem five22108 : run (JointEval.check .five) 22108 4 = true := by decide +kernel
private theorem five22112 : run (JointEval.check .five) 22112 4 = true := by decide +kernel
private theorem five22116 : run (JointEval.check .five) 22116 4 = true := by decide +kernel
private theorem five22120 : run (JointEval.check .five) 22120 4 = true := by decide +kernel
private theorem five22124 : run (JointEval.check .five) 22124 4 = true := by decide +kernel
private theorem five22128 : run (JointEval.check .five) 22128 4 = true := by decide +kernel
private theorem five22132 : run (JointEval.check .five) 22132 4 = true := by decide +kernel
private theorem five22136 : run (JointEval.check .five) 22136 4 = true := by decide +kernel
private theorem five22140 : run (JointEval.check .five) 22140 4 = true := by decide +kernel
theorem five : Span (JointEval.check .five) 22016 22144 := (join (join (join (join (join (sound five22016) (sound five22020)) (join (sound five22024) (sound five22028))) (join (join (sound five22032) (sound five22036)) (join (sound five22040) (sound five22044)))) (join (join (join (sound five22048) (sound five22052)) (join (sound five22056) (sound five22060))) (join (join (sound five22064) (sound five22068)) (join (sound five22072) (sound five22076))))) (join (join (join (join (sound five22080) (sound five22084)) (join (sound five22088) (sound five22092))) (join (join (sound five22096) (sound five22100)) (join (sound five22104) (sound five22108)))) (join (join (join (sound five22112) (sound five22116)) (join (sound five22120) (sound five22124))) (join (join (sound five22128) (sound five22132)) (join (sound five22136) (sound five22140))))))
end TuranK4Minus.JointShapeChecks7.B172
