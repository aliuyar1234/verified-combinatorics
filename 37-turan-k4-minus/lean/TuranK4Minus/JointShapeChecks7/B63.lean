import TuranK4Minus.JointEval
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.JointShapeChecks7.B63
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five8064 : run (JointEval.check .five) 8064 4 = true := by decide +kernel
private theorem five8068 : run (JointEval.check .five) 8068 4 = true := by decide +kernel
private theorem five8072 : run (JointEval.check .five) 8072 4 = true := by decide +kernel
private theorem five8076 : run (JointEval.check .five) 8076 4 = true := by decide +kernel
private theorem five8080 : run (JointEval.check .five) 8080 4 = true := by decide +kernel
private theorem five8084 : run (JointEval.check .five) 8084 4 = true := by decide +kernel
private theorem five8088 : run (JointEval.check .five) 8088 4 = true := by decide +kernel
private theorem five8092 : run (JointEval.check .five) 8092 4 = true := by decide +kernel
private theorem five8096 : run (JointEval.check .five) 8096 4 = true := by decide +kernel
private theorem five8100 : run (JointEval.check .five) 8100 4 = true := by decide +kernel
private theorem five8104 : run (JointEval.check .five) 8104 4 = true := by decide +kernel
private theorem five8108 : run (JointEval.check .five) 8108 4 = true := by decide +kernel
private theorem five8112 : run (JointEval.check .five) 8112 4 = true := by decide +kernel
private theorem five8116 : run (JointEval.check .five) 8116 4 = true := by decide +kernel
private theorem five8120 : run (JointEval.check .five) 8120 4 = true := by decide +kernel
private theorem five8124 : run (JointEval.check .five) 8124 4 = true := by decide +kernel
private theorem five8128 : run (JointEval.check .five) 8128 4 = true := by decide +kernel
private theorem five8132 : run (JointEval.check .five) 8132 4 = true := by decide +kernel
private theorem five8136 : run (JointEval.check .five) 8136 4 = true := by decide +kernel
private theorem five8140 : run (JointEval.check .five) 8140 4 = true := by decide +kernel
private theorem five8144 : run (JointEval.check .five) 8144 4 = true := by decide +kernel
private theorem five8148 : run (JointEval.check .five) 8148 4 = true := by decide +kernel
private theorem five8152 : run (JointEval.check .five) 8152 4 = true := by decide +kernel
private theorem five8156 : run (JointEval.check .five) 8156 4 = true := by decide +kernel
private theorem five8160 : run (JointEval.check .five) 8160 4 = true := by decide +kernel
private theorem five8164 : run (JointEval.check .five) 8164 4 = true := by decide +kernel
private theorem five8168 : run (JointEval.check .five) 8168 4 = true := by decide +kernel
private theorem five8172 : run (JointEval.check .five) 8172 4 = true := by decide +kernel
private theorem five8176 : run (JointEval.check .five) 8176 4 = true := by decide +kernel
private theorem five8180 : run (JointEval.check .five) 8180 4 = true := by decide +kernel
private theorem five8184 : run (JointEval.check .five) 8184 4 = true := by decide +kernel
private theorem five8188 : run (JointEval.check .five) 8188 4 = true := by decide +kernel
theorem five : Span (JointEval.check .five) 8064 8192 := (join (join (join (join (join (sound five8064) (sound five8068)) (join (sound five8072) (sound five8076))) (join (join (sound five8080) (sound five8084)) (join (sound five8088) (sound five8092)))) (join (join (join (sound five8096) (sound five8100)) (join (sound five8104) (sound five8108))) (join (join (sound five8112) (sound five8116)) (join (sound five8120) (sound five8124))))) (join (join (join (join (sound five8128) (sound five8132)) (join (sound five8136) (sound five8140))) (join (join (sound five8144) (sound five8148)) (join (sound five8152) (sound five8156)))) (join (join (join (sound five8160) (sound five8164)) (join (sound five8168) (sound five8172))) (join (join (sound five8176) (sound five8180)) (join (sound five8184) (sound five8188))))))
end TuranK4Minus.JointShapeChecks7.B63
