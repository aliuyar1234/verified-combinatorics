import TuranK4Minus.JointEval
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.JointShapeChecks7.B164
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five20992 : run (JointEval.check .five) 20992 4 = true := by decide +kernel
private theorem five20996 : run (JointEval.check .five) 20996 4 = true := by decide +kernel
private theorem five21000 : run (JointEval.check .five) 21000 4 = true := by decide +kernel
private theorem five21004 : run (JointEval.check .five) 21004 4 = true := by decide +kernel
private theorem five21008 : run (JointEval.check .five) 21008 4 = true := by decide +kernel
private theorem five21012 : run (JointEval.check .five) 21012 4 = true := by decide +kernel
private theorem five21016 : run (JointEval.check .five) 21016 4 = true := by decide +kernel
private theorem five21020 : run (JointEval.check .five) 21020 4 = true := by decide +kernel
private theorem five21024 : run (JointEval.check .five) 21024 4 = true := by decide +kernel
private theorem five21028 : run (JointEval.check .five) 21028 4 = true := by decide +kernel
private theorem five21032 : run (JointEval.check .five) 21032 4 = true := by decide +kernel
private theorem five21036 : run (JointEval.check .five) 21036 4 = true := by decide +kernel
private theorem five21040 : run (JointEval.check .five) 21040 4 = true := by decide +kernel
private theorem five21044 : run (JointEval.check .five) 21044 4 = true := by decide +kernel
private theorem five21048 : run (JointEval.check .five) 21048 4 = true := by decide +kernel
private theorem five21052 : run (JointEval.check .five) 21052 4 = true := by decide +kernel
private theorem five21056 : run (JointEval.check .five) 21056 4 = true := by decide +kernel
private theorem five21060 : run (JointEval.check .five) 21060 4 = true := by decide +kernel
private theorem five21064 : run (JointEval.check .five) 21064 4 = true := by decide +kernel
private theorem five21068 : run (JointEval.check .five) 21068 4 = true := by decide +kernel
private theorem five21072 : run (JointEval.check .five) 21072 4 = true := by decide +kernel
private theorem five21076 : run (JointEval.check .five) 21076 4 = true := by decide +kernel
private theorem five21080 : run (JointEval.check .five) 21080 4 = true := by decide +kernel
private theorem five21084 : run (JointEval.check .five) 21084 4 = true := by decide +kernel
private theorem five21088 : run (JointEval.check .five) 21088 4 = true := by decide +kernel
private theorem five21092 : run (JointEval.check .five) 21092 4 = true := by decide +kernel
private theorem five21096 : run (JointEval.check .five) 21096 4 = true := by decide +kernel
private theorem five21100 : run (JointEval.check .five) 21100 4 = true := by decide +kernel
private theorem five21104 : run (JointEval.check .five) 21104 4 = true := by decide +kernel
private theorem five21108 : run (JointEval.check .five) 21108 4 = true := by decide +kernel
private theorem five21112 : run (JointEval.check .five) 21112 4 = true := by decide +kernel
private theorem five21116 : run (JointEval.check .five) 21116 4 = true := by decide +kernel
theorem five : Span (JointEval.check .five) 20992 21120 := (join (join (join (join (join (sound five20992) (sound five20996)) (join (sound five21000) (sound five21004))) (join (join (sound five21008) (sound five21012)) (join (sound five21016) (sound five21020)))) (join (join (join (sound five21024) (sound five21028)) (join (sound five21032) (sound five21036))) (join (join (sound five21040) (sound five21044)) (join (sound five21048) (sound five21052))))) (join (join (join (join (sound five21056) (sound five21060)) (join (sound five21064) (sound five21068))) (join (join (sound five21072) (sound five21076)) (join (sound five21080) (sound five21084)))) (join (join (join (sound five21088) (sound five21092)) (join (sound five21096) (sound five21100))) (join (join (sound five21104) (sound five21108)) (join (sound five21112) (sound five21116))))))
end TuranK4Minus.JointShapeChecks7.B164
