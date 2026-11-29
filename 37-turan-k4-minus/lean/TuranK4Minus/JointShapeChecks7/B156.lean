import TuranK4Minus.JointEval
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.JointShapeChecks7.B156
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five19968 : run (JointEval.check .five) 19968 4 = true := by decide +kernel
private theorem five19972 : run (JointEval.check .five) 19972 4 = true := by decide +kernel
private theorem five19976 : run (JointEval.check .five) 19976 4 = true := by decide +kernel
private theorem five19980 : run (JointEval.check .five) 19980 4 = true := by decide +kernel
private theorem five19984 : run (JointEval.check .five) 19984 4 = true := by decide +kernel
private theorem five19988 : run (JointEval.check .five) 19988 4 = true := by decide +kernel
private theorem five19992 : run (JointEval.check .five) 19992 4 = true := by decide +kernel
private theorem five19996 : run (JointEval.check .five) 19996 4 = true := by decide +kernel
private theorem five20000 : run (JointEval.check .five) 20000 4 = true := by decide +kernel
private theorem five20004 : run (JointEval.check .five) 20004 4 = true := by decide +kernel
private theorem five20008 : run (JointEval.check .five) 20008 4 = true := by decide +kernel
private theorem five20012 : run (JointEval.check .five) 20012 4 = true := by decide +kernel
private theorem five20016 : run (JointEval.check .five) 20016 4 = true := by decide +kernel
private theorem five20020 : run (JointEval.check .five) 20020 4 = true := by decide +kernel
private theorem five20024 : run (JointEval.check .five) 20024 4 = true := by decide +kernel
private theorem five20028 : run (JointEval.check .five) 20028 4 = true := by decide +kernel
private theorem five20032 : run (JointEval.check .five) 20032 4 = true := by decide +kernel
private theorem five20036 : run (JointEval.check .five) 20036 4 = true := by decide +kernel
private theorem five20040 : run (JointEval.check .five) 20040 4 = true := by decide +kernel
private theorem five20044 : run (JointEval.check .five) 20044 4 = true := by decide +kernel
private theorem five20048 : run (JointEval.check .five) 20048 4 = true := by decide +kernel
private theorem five20052 : run (JointEval.check .five) 20052 4 = true := by decide +kernel
private theorem five20056 : run (JointEval.check .five) 20056 4 = true := by decide +kernel
private theorem five20060 : run (JointEval.check .five) 20060 4 = true := by decide +kernel
private theorem five20064 : run (JointEval.check .five) 20064 4 = true := by decide +kernel
private theorem five20068 : run (JointEval.check .five) 20068 4 = true := by decide +kernel
private theorem five20072 : run (JointEval.check .five) 20072 4 = true := by decide +kernel
private theorem five20076 : run (JointEval.check .five) 20076 4 = true := by decide +kernel
private theorem five20080 : run (JointEval.check .five) 20080 4 = true := by decide +kernel
private theorem five20084 : run (JointEval.check .five) 20084 4 = true := by decide +kernel
private theorem five20088 : run (JointEval.check .five) 20088 4 = true := by decide +kernel
private theorem five20092 : run (JointEval.check .five) 20092 4 = true := by decide +kernel
theorem five : Span (JointEval.check .five) 19968 20096 := (join (join (join (join (join (sound five19968) (sound five19972)) (join (sound five19976) (sound five19980))) (join (join (sound five19984) (sound five19988)) (join (sound five19992) (sound five19996)))) (join (join (join (sound five20000) (sound five20004)) (join (sound five20008) (sound five20012))) (join (join (sound five20016) (sound five20020)) (join (sound five20024) (sound five20028))))) (join (join (join (join (sound five20032) (sound five20036)) (join (sound five20040) (sound five20044))) (join (join (sound five20048) (sound five20052)) (join (sound five20056) (sound five20060)))) (join (join (join (sound five20064) (sound five20068)) (join (sound five20072) (sound five20076))) (join (join (sound five20080) (sound five20084)) (join (sound five20088) (sound five20092))))))
end TuranK4Minus.JointShapeChecks7.B156
