import TuranK4Minus.JointEval
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.JointShapeChecks7.B133
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five17024 : run (JointEval.check .five) 17024 4 = true := by decide +kernel
private theorem five17028 : run (JointEval.check .five) 17028 4 = true := by decide +kernel
private theorem five17032 : run (JointEval.check .five) 17032 4 = true := by decide +kernel
private theorem five17036 : run (JointEval.check .five) 17036 4 = true := by decide +kernel
private theorem five17040 : run (JointEval.check .five) 17040 4 = true := by decide +kernel
private theorem five17044 : run (JointEval.check .five) 17044 4 = true := by decide +kernel
private theorem five17048 : run (JointEval.check .five) 17048 4 = true := by decide +kernel
private theorem five17052 : run (JointEval.check .five) 17052 4 = true := by decide +kernel
private theorem five17056 : run (JointEval.check .five) 17056 4 = true := by decide +kernel
private theorem five17060 : run (JointEval.check .five) 17060 4 = true := by decide +kernel
private theorem five17064 : run (JointEval.check .five) 17064 4 = true := by decide +kernel
private theorem five17068 : run (JointEval.check .five) 17068 4 = true := by decide +kernel
private theorem five17072 : run (JointEval.check .five) 17072 4 = true := by decide +kernel
private theorem five17076 : run (JointEval.check .five) 17076 4 = true := by decide +kernel
private theorem five17080 : run (JointEval.check .five) 17080 4 = true := by decide +kernel
private theorem five17084 : run (JointEval.check .five) 17084 4 = true := by decide +kernel
private theorem five17088 : run (JointEval.check .five) 17088 4 = true := by decide +kernel
private theorem five17092 : run (JointEval.check .five) 17092 4 = true := by decide +kernel
private theorem five17096 : run (JointEval.check .five) 17096 4 = true := by decide +kernel
private theorem five17100 : run (JointEval.check .five) 17100 4 = true := by decide +kernel
private theorem five17104 : run (JointEval.check .five) 17104 4 = true := by decide +kernel
private theorem five17108 : run (JointEval.check .five) 17108 4 = true := by decide +kernel
private theorem five17112 : run (JointEval.check .five) 17112 4 = true := by decide +kernel
private theorem five17116 : run (JointEval.check .five) 17116 4 = true := by decide +kernel
private theorem five17120 : run (JointEval.check .five) 17120 4 = true := by decide +kernel
private theorem five17124 : run (JointEval.check .five) 17124 4 = true := by decide +kernel
private theorem five17128 : run (JointEval.check .five) 17128 4 = true := by decide +kernel
private theorem five17132 : run (JointEval.check .five) 17132 4 = true := by decide +kernel
private theorem five17136 : run (JointEval.check .five) 17136 4 = true := by decide +kernel
private theorem five17140 : run (JointEval.check .five) 17140 4 = true := by decide +kernel
private theorem five17144 : run (JointEval.check .five) 17144 4 = true := by decide +kernel
private theorem five17148 : run (JointEval.check .five) 17148 4 = true := by decide +kernel
theorem five : Span (JointEval.check .five) 17024 17152 := (join (join (join (join (join (sound five17024) (sound five17028)) (join (sound five17032) (sound five17036))) (join (join (sound five17040) (sound five17044)) (join (sound five17048) (sound five17052)))) (join (join (join (sound five17056) (sound five17060)) (join (sound five17064) (sound five17068))) (join (join (sound five17072) (sound five17076)) (join (sound five17080) (sound five17084))))) (join (join (join (join (sound five17088) (sound five17092)) (join (sound five17096) (sound five17100))) (join (join (sound five17104) (sound five17108)) (join (sound five17112) (sound five17116)))) (join (join (join (sound five17120) (sound five17124)) (join (sound five17128) (sound five17132))) (join (join (sound five17136) (sound five17140)) (join (sound five17144) (sound five17148))))))
end TuranK4Minus.JointShapeChecks7.B133
