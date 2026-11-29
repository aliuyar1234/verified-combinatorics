import TuranK4Minus.JointEval
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.JointShapeChecks7.B157
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five20096 : run (JointEval.check .five) 20096 4 = true := by decide +kernel
private theorem five20100 : run (JointEval.check .five) 20100 4 = true := by decide +kernel
private theorem five20104 : run (JointEval.check .five) 20104 4 = true := by decide +kernel
private theorem five20108 : run (JointEval.check .five) 20108 4 = true := by decide +kernel
private theorem five20112 : run (JointEval.check .five) 20112 4 = true := by decide +kernel
private theorem five20116 : run (JointEval.check .five) 20116 4 = true := by decide +kernel
private theorem five20120 : run (JointEval.check .five) 20120 4 = true := by decide +kernel
private theorem five20124 : run (JointEval.check .five) 20124 4 = true := by decide +kernel
private theorem five20128 : run (JointEval.check .five) 20128 4 = true := by decide +kernel
private theorem five20132 : run (JointEval.check .five) 20132 4 = true := by decide +kernel
private theorem five20136 : run (JointEval.check .five) 20136 4 = true := by decide +kernel
private theorem five20140 : run (JointEval.check .five) 20140 4 = true := by decide +kernel
private theorem five20144 : run (JointEval.check .five) 20144 4 = true := by decide +kernel
private theorem five20148 : run (JointEval.check .five) 20148 4 = true := by decide +kernel
private theorem five20152 : run (JointEval.check .five) 20152 4 = true := by decide +kernel
private theorem five20156 : run (JointEval.check .five) 20156 4 = true := by decide +kernel
private theorem five20160 : run (JointEval.check .five) 20160 4 = true := by decide +kernel
private theorem five20164 : run (JointEval.check .five) 20164 4 = true := by decide +kernel
private theorem five20168 : run (JointEval.check .five) 20168 4 = true := by decide +kernel
private theorem five20172 : run (JointEval.check .five) 20172 4 = true := by decide +kernel
private theorem five20176 : run (JointEval.check .five) 20176 4 = true := by decide +kernel
private theorem five20180 : run (JointEval.check .five) 20180 4 = true := by decide +kernel
private theorem five20184 : run (JointEval.check .five) 20184 4 = true := by decide +kernel
private theorem five20188 : run (JointEval.check .five) 20188 4 = true := by decide +kernel
private theorem five20192 : run (JointEval.check .five) 20192 4 = true := by decide +kernel
private theorem five20196 : run (JointEval.check .five) 20196 4 = true := by decide +kernel
private theorem five20200 : run (JointEval.check .five) 20200 4 = true := by decide +kernel
private theorem five20204 : run (JointEval.check .five) 20204 4 = true := by decide +kernel
private theorem five20208 : run (JointEval.check .five) 20208 4 = true := by decide +kernel
private theorem five20212 : run (JointEval.check .five) 20212 4 = true := by decide +kernel
private theorem five20216 : run (JointEval.check .five) 20216 4 = true := by decide +kernel
private theorem five20220 : run (JointEval.check .five) 20220 4 = true := by decide +kernel
theorem five : Span (JointEval.check .five) 20096 20224 := (join (join (join (join (join (sound five20096) (sound five20100)) (join (sound five20104) (sound five20108))) (join (join (sound five20112) (sound five20116)) (join (sound five20120) (sound five20124)))) (join (join (join (sound five20128) (sound five20132)) (join (sound five20136) (sound five20140))) (join (join (sound five20144) (sound five20148)) (join (sound five20152) (sound five20156))))) (join (join (join (join (sound five20160) (sound five20164)) (join (sound five20168) (sound five20172))) (join (join (sound five20176) (sound five20180)) (join (sound five20184) (sound five20188)))) (join (join (join (sound five20192) (sound five20196)) (join (sound five20200) (sound five20204))) (join (join (sound five20208) (sound five20212)) (join (sound five20216) (sound five20220))))))
end TuranK4Minus.JointShapeChecks7.B157
