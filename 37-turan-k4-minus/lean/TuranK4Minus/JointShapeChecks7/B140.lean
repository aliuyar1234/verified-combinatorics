import TuranK4Minus.JointEval
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.JointShapeChecks7.B140
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five17920 : run (JointEval.check .five) 17920 4 = true := by decide +kernel
private theorem five17924 : run (JointEval.check .five) 17924 4 = true := by decide +kernel
private theorem five17928 : run (JointEval.check .five) 17928 4 = true := by decide +kernel
private theorem five17932 : run (JointEval.check .five) 17932 4 = true := by decide +kernel
private theorem five17936 : run (JointEval.check .five) 17936 4 = true := by decide +kernel
private theorem five17940 : run (JointEval.check .five) 17940 4 = true := by decide +kernel
private theorem five17944 : run (JointEval.check .five) 17944 4 = true := by decide +kernel
private theorem five17948 : run (JointEval.check .five) 17948 4 = true := by decide +kernel
private theorem five17952 : run (JointEval.check .five) 17952 4 = true := by decide +kernel
private theorem five17956 : run (JointEval.check .five) 17956 4 = true := by decide +kernel
private theorem five17960 : run (JointEval.check .five) 17960 4 = true := by decide +kernel
private theorem five17964 : run (JointEval.check .five) 17964 4 = true := by decide +kernel
private theorem five17968 : run (JointEval.check .five) 17968 4 = true := by decide +kernel
private theorem five17972 : run (JointEval.check .five) 17972 4 = true := by decide +kernel
private theorem five17976 : run (JointEval.check .five) 17976 4 = true := by decide +kernel
private theorem five17980 : run (JointEval.check .five) 17980 4 = true := by decide +kernel
private theorem five17984 : run (JointEval.check .five) 17984 4 = true := by decide +kernel
private theorem five17988 : run (JointEval.check .five) 17988 4 = true := by decide +kernel
private theorem five17992 : run (JointEval.check .five) 17992 4 = true := by decide +kernel
private theorem five17996 : run (JointEval.check .five) 17996 4 = true := by decide +kernel
private theorem five18000 : run (JointEval.check .five) 18000 4 = true := by decide +kernel
private theorem five18004 : run (JointEval.check .five) 18004 4 = true := by decide +kernel
private theorem five18008 : run (JointEval.check .five) 18008 4 = true := by decide +kernel
private theorem five18012 : run (JointEval.check .five) 18012 4 = true := by decide +kernel
private theorem five18016 : run (JointEval.check .five) 18016 4 = true := by decide +kernel
private theorem five18020 : run (JointEval.check .five) 18020 4 = true := by decide +kernel
private theorem five18024 : run (JointEval.check .five) 18024 4 = true := by decide +kernel
private theorem five18028 : run (JointEval.check .five) 18028 4 = true := by decide +kernel
private theorem five18032 : run (JointEval.check .five) 18032 4 = true := by decide +kernel
private theorem five18036 : run (JointEval.check .five) 18036 4 = true := by decide +kernel
private theorem five18040 : run (JointEval.check .five) 18040 4 = true := by decide +kernel
private theorem five18044 : run (JointEval.check .five) 18044 4 = true := by decide +kernel
theorem five : Span (JointEval.check .five) 17920 18048 := (join (join (join (join (join (sound five17920) (sound five17924)) (join (sound five17928) (sound five17932))) (join (join (sound five17936) (sound five17940)) (join (sound five17944) (sound five17948)))) (join (join (join (sound five17952) (sound five17956)) (join (sound five17960) (sound five17964))) (join (join (sound five17968) (sound five17972)) (join (sound five17976) (sound five17980))))) (join (join (join (join (sound five17984) (sound five17988)) (join (sound five17992) (sound five17996))) (join (join (sound five18000) (sound five18004)) (join (sound five18008) (sound five18012)))) (join (join (join (sound five18016) (sound five18020)) (join (sound five18024) (sound five18028))) (join (join (sound five18032) (sound five18036)) (join (sound five18040) (sound five18044))))))
end TuranK4Minus.JointShapeChecks7.B140
