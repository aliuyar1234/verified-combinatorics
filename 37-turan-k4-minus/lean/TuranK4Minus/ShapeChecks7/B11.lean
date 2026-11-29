import TuranK4Minus.ShapeKernel
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B11
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem three1056 : run (fastShapeOK .three) 1056 4 = true := by decide +kernel
private theorem three1060 : run (fastShapeOK .three) 1060 4 = true := by decide +kernel
private theorem three1064 : run (fastShapeOK .three) 1064 4 = true := by decide +kernel
private theorem three1068 : run (fastShapeOK .three) 1068 4 = true := by decide +kernel
private theorem three1072 : run (fastShapeOK .three) 1072 4 = true := by decide +kernel
private theorem three1076 : run (fastShapeOK .three) 1076 4 = true := by decide +kernel
private theorem three1080 : run (fastShapeOK .three) 1080 4 = true := by decide +kernel
private theorem three1084 : run (fastShapeOK .three) 1084 4 = true := by decide +kernel
private theorem three1088 : run (fastShapeOK .three) 1088 4 = true := by decide +kernel
private theorem three1092 : run (fastShapeOK .three) 1092 4 = true := by decide +kernel
private theorem three1096 : run (fastShapeOK .three) 1096 4 = true := by decide +kernel
private theorem three1100 : run (fastShapeOK .three) 1100 4 = true := by decide +kernel
private theorem three1104 : run (fastShapeOK .three) 1104 2 = true := by decide +kernel
theorem three : Span (fastShapeOK .three) 1056 1106 := (join (join (join (sound three1056) (join (sound three1060) (sound three1064))) (join (sound three1068) (join (sound three1072) (sound three1076)))) (join (join (sound three1080) (join (sound three1084) (sound three1088))) (join (join (sound three1092) (sound three1096)) (join (sound three1100) (sound three1104)))))
private theorem five1056 : run (fastShapeOK .five) 1056 4 = true := by decide +kernel
private theorem five1060 : run (fastShapeOK .five) 1060 4 = true := by decide +kernel
private theorem five1064 : run (fastShapeOK .five) 1064 4 = true := by decide +kernel
private theorem five1068 : run (fastShapeOK .five) 1068 4 = true := by decide +kernel
private theorem five1072 : run (fastShapeOK .five) 1072 4 = true := by decide +kernel
private theorem five1076 : run (fastShapeOK .five) 1076 4 = true := by decide +kernel
private theorem five1080 : run (fastShapeOK .five) 1080 4 = true := by decide +kernel
private theorem five1084 : run (fastShapeOK .five) 1084 4 = true := by decide +kernel
private theorem five1088 : run (fastShapeOK .five) 1088 4 = true := by decide +kernel
private theorem five1092 : run (fastShapeOK .five) 1092 4 = true := by decide +kernel
private theorem five1096 : run (fastShapeOK .five) 1096 4 = true := by decide +kernel
private theorem five1100 : run (fastShapeOK .five) 1100 4 = true := by decide +kernel
private theorem five1104 : run (fastShapeOK .five) 1104 4 = true := by decide +kernel
private theorem five1108 : run (fastShapeOK .five) 1108 4 = true := by decide +kernel
private theorem five1112 : run (fastShapeOK .five) 1112 4 = true := by decide +kernel
private theorem five1116 : run (fastShapeOK .five) 1116 4 = true := by decide +kernel
private theorem five1120 : run (fastShapeOK .five) 1120 4 = true := by decide +kernel
private theorem five1124 : run (fastShapeOK .five) 1124 4 = true := by decide +kernel
private theorem five1128 : run (fastShapeOK .five) 1128 4 = true := by decide +kernel
private theorem five1132 : run (fastShapeOK .five) 1132 4 = true := by decide +kernel
private theorem five1136 : run (fastShapeOK .five) 1136 4 = true := by decide +kernel
private theorem five1140 : run (fastShapeOK .five) 1140 4 = true := by decide +kernel
private theorem five1144 : run (fastShapeOK .five) 1144 4 = true := by decide +kernel
private theorem five1148 : run (fastShapeOK .five) 1148 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 1056 1152 := (join (join (join (join (sound five1056) (join (sound five1060) (sound five1064))) (join (sound five1068) (join (sound five1072) (sound five1076)))) (join (join (sound five1080) (join (sound five1084) (sound five1088))) (join (sound five1092) (join (sound five1096) (sound five1100))))) (join (join (join (sound five1104) (join (sound five1108) (sound five1112))) (join (sound five1116) (join (sound five1120) (sound five1124)))) (join (join (sound five1128) (join (sound five1132) (sound five1136))) (join (sound five1140) (join (sound five1144) (sound five1148))))))
end TuranK4Minus.ShapeChecks7.B11
