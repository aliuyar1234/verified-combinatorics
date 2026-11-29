import TuranK4Minus.JointEval
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.JointShapeChecks7.B85
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five10880 : run (JointEval.check .five) 10880 4 = true := by decide +kernel
private theorem five10884 : run (JointEval.check .five) 10884 4 = true := by decide +kernel
private theorem five10888 : run (JointEval.check .five) 10888 4 = true := by decide +kernel
private theorem five10892 : run (JointEval.check .five) 10892 4 = true := by decide +kernel
private theorem five10896 : run (JointEval.check .five) 10896 4 = true := by decide +kernel
private theorem five10900 : run (JointEval.check .five) 10900 4 = true := by decide +kernel
private theorem five10904 : run (JointEval.check .five) 10904 4 = true := by decide +kernel
private theorem five10908 : run (JointEval.check .five) 10908 4 = true := by decide +kernel
private theorem five10912 : run (JointEval.check .five) 10912 4 = true := by decide +kernel
private theorem five10916 : run (JointEval.check .five) 10916 4 = true := by decide +kernel
private theorem five10920 : run (JointEval.check .five) 10920 4 = true := by decide +kernel
private theorem five10924 : run (JointEval.check .five) 10924 4 = true := by decide +kernel
private theorem five10928 : run (JointEval.check .five) 10928 4 = true := by decide +kernel
private theorem five10932 : run (JointEval.check .five) 10932 4 = true := by decide +kernel
private theorem five10936 : run (JointEval.check .five) 10936 4 = true := by decide +kernel
private theorem five10940 : run (JointEval.check .five) 10940 4 = true := by decide +kernel
private theorem five10944 : run (JointEval.check .five) 10944 4 = true := by decide +kernel
private theorem five10948 : run (JointEval.check .five) 10948 4 = true := by decide +kernel
private theorem five10952 : run (JointEval.check .five) 10952 4 = true := by decide +kernel
private theorem five10956 : run (JointEval.check .five) 10956 4 = true := by decide +kernel
private theorem five10960 : run (JointEval.check .five) 10960 4 = true := by decide +kernel
private theorem five10964 : run (JointEval.check .five) 10964 4 = true := by decide +kernel
private theorem five10968 : run (JointEval.check .five) 10968 4 = true := by decide +kernel
private theorem five10972 : run (JointEval.check .five) 10972 4 = true := by decide +kernel
private theorem five10976 : run (JointEval.check .five) 10976 4 = true := by decide +kernel
private theorem five10980 : run (JointEval.check .five) 10980 4 = true := by decide +kernel
private theorem five10984 : run (JointEval.check .five) 10984 4 = true := by decide +kernel
private theorem five10988 : run (JointEval.check .five) 10988 4 = true := by decide +kernel
private theorem five10992 : run (JointEval.check .five) 10992 4 = true := by decide +kernel
private theorem five10996 : run (JointEval.check .five) 10996 4 = true := by decide +kernel
private theorem five11000 : run (JointEval.check .five) 11000 4 = true := by decide +kernel
private theorem five11004 : run (JointEval.check .five) 11004 4 = true := by decide +kernel
theorem five : Span (JointEval.check .five) 10880 11008 := (join (join (join (join (join (sound five10880) (sound five10884)) (join (sound five10888) (sound five10892))) (join (join (sound five10896) (sound five10900)) (join (sound five10904) (sound five10908)))) (join (join (join (sound five10912) (sound five10916)) (join (sound five10920) (sound five10924))) (join (join (sound five10928) (sound five10932)) (join (sound five10936) (sound five10940))))) (join (join (join (join (sound five10944) (sound five10948)) (join (sound five10952) (sound five10956))) (join (join (sound five10960) (sound five10964)) (join (sound five10968) (sound five10972)))) (join (join (join (sound five10976) (sound five10980)) (join (sound five10984) (sound five10988))) (join (join (sound five10992) (sound five10996)) (join (sound five11000) (sound five11004))))))
end TuranK4Minus.JointShapeChecks7.B85
