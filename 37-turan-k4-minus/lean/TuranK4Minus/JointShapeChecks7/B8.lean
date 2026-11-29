import TuranK4Minus.JointEval
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.JointShapeChecks7.B8
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem three1024 : run (JointEval.check .three) 1024 4 = true := by decide +kernel
private theorem three1028 : run (JointEval.check .three) 1028 4 = true := by decide +kernel
private theorem three1032 : run (JointEval.check .three) 1032 4 = true := by decide +kernel
private theorem three1036 : run (JointEval.check .three) 1036 4 = true := by decide +kernel
private theorem three1040 : run (JointEval.check .three) 1040 4 = true := by decide +kernel
private theorem three1044 : run (JointEval.check .three) 1044 4 = true := by decide +kernel
private theorem three1048 : run (JointEval.check .three) 1048 4 = true := by decide +kernel
private theorem three1052 : run (JointEval.check .three) 1052 4 = true := by decide +kernel
private theorem three1056 : run (JointEval.check .three) 1056 4 = true := by decide +kernel
private theorem three1060 : run (JointEval.check .three) 1060 4 = true := by decide +kernel
private theorem three1064 : run (JointEval.check .three) 1064 4 = true := by decide +kernel
private theorem three1068 : run (JointEval.check .three) 1068 4 = true := by decide +kernel
private theorem three1072 : run (JointEval.check .three) 1072 4 = true := by decide +kernel
private theorem three1076 : run (JointEval.check .three) 1076 4 = true := by decide +kernel
private theorem three1080 : run (JointEval.check .three) 1080 4 = true := by decide +kernel
private theorem three1084 : run (JointEval.check .three) 1084 4 = true := by decide +kernel
private theorem three1088 : run (JointEval.check .three) 1088 4 = true := by decide +kernel
private theorem three1092 : run (JointEval.check .three) 1092 4 = true := by decide +kernel
private theorem three1096 : run (JointEval.check .three) 1096 4 = true := by decide +kernel
private theorem three1100 : run (JointEval.check .three) 1100 4 = true := by decide +kernel
private theorem three1104 : run (JointEval.check .three) 1104 2 = true := by decide +kernel
theorem three : Span (JointEval.check .three) 1024 1106 := (join (join (join (join (sound three1024) (sound three1028)) (join (sound three1032) (join (sound three1036) (sound three1040)))) (join (join (sound three1044) (sound three1048)) (join (sound three1052) (join (sound three1056) (sound three1060))))) (join (join (join (sound three1064) (sound three1068)) (join (sound three1072) (join (sound three1076) (sound three1080)))) (join (join (sound three1084) (join (sound three1088) (sound three1092))) (join (sound three1096) (join (sound three1100) (sound three1104))))))
private theorem five1024 : run (JointEval.check .five) 1024 4 = true := by decide +kernel
private theorem five1028 : run (JointEval.check .five) 1028 4 = true := by decide +kernel
private theorem five1032 : run (JointEval.check .five) 1032 4 = true := by decide +kernel
private theorem five1036 : run (JointEval.check .five) 1036 4 = true := by decide +kernel
private theorem five1040 : run (JointEval.check .five) 1040 4 = true := by decide +kernel
private theorem five1044 : run (JointEval.check .five) 1044 4 = true := by decide +kernel
private theorem five1048 : run (JointEval.check .five) 1048 4 = true := by decide +kernel
private theorem five1052 : run (JointEval.check .five) 1052 4 = true := by decide +kernel
private theorem five1056 : run (JointEval.check .five) 1056 4 = true := by decide +kernel
private theorem five1060 : run (JointEval.check .five) 1060 4 = true := by decide +kernel
private theorem five1064 : run (JointEval.check .five) 1064 4 = true := by decide +kernel
private theorem five1068 : run (JointEval.check .five) 1068 4 = true := by decide +kernel
private theorem five1072 : run (JointEval.check .five) 1072 4 = true := by decide +kernel
private theorem five1076 : run (JointEval.check .five) 1076 4 = true := by decide +kernel
private theorem five1080 : run (JointEval.check .five) 1080 4 = true := by decide +kernel
private theorem five1084 : run (JointEval.check .five) 1084 4 = true := by decide +kernel
private theorem five1088 : run (JointEval.check .five) 1088 4 = true := by decide +kernel
private theorem five1092 : run (JointEval.check .five) 1092 4 = true := by decide +kernel
private theorem five1096 : run (JointEval.check .five) 1096 4 = true := by decide +kernel
private theorem five1100 : run (JointEval.check .five) 1100 4 = true := by decide +kernel
private theorem five1104 : run (JointEval.check .five) 1104 4 = true := by decide +kernel
private theorem five1108 : run (JointEval.check .five) 1108 4 = true := by decide +kernel
private theorem five1112 : run (JointEval.check .five) 1112 4 = true := by decide +kernel
private theorem five1116 : run (JointEval.check .five) 1116 4 = true := by decide +kernel
private theorem five1120 : run (JointEval.check .five) 1120 4 = true := by decide +kernel
private theorem five1124 : run (JointEval.check .five) 1124 4 = true := by decide +kernel
private theorem five1128 : run (JointEval.check .five) 1128 4 = true := by decide +kernel
private theorem five1132 : run (JointEval.check .five) 1132 4 = true := by decide +kernel
private theorem five1136 : run (JointEval.check .five) 1136 4 = true := by decide +kernel
private theorem five1140 : run (JointEval.check .five) 1140 4 = true := by decide +kernel
private theorem five1144 : run (JointEval.check .five) 1144 4 = true := by decide +kernel
private theorem five1148 : run (JointEval.check .five) 1148 4 = true := by decide +kernel
theorem five : Span (JointEval.check .five) 1024 1152 := (join (join (join (join (join (sound five1024) (sound five1028)) (join (sound five1032) (sound five1036))) (join (join (sound five1040) (sound five1044)) (join (sound five1048) (sound five1052)))) (join (join (join (sound five1056) (sound five1060)) (join (sound five1064) (sound five1068))) (join (join (sound five1072) (sound five1076)) (join (sound five1080) (sound five1084))))) (join (join (join (join (sound five1088) (sound five1092)) (join (sound five1096) (sound five1100))) (join (join (sound five1104) (sound five1108)) (join (sound five1112) (sound five1116)))) (join (join (join (sound five1120) (sound five1124)) (join (sound five1128) (sound five1132))) (join (join (sound five1136) (sound five1140)) (join (sound five1144) (sound five1148))))))
end TuranK4Minus.JointShapeChecks7.B8
