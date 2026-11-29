import TuranK4Minus.JointEval
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.JointShapeChecks7.B62
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five7936 : run (JointEval.check .five) 7936 4 = true := by decide +kernel
private theorem five7940 : run (JointEval.check .five) 7940 4 = true := by decide +kernel
private theorem five7944 : run (JointEval.check .five) 7944 4 = true := by decide +kernel
private theorem five7948 : run (JointEval.check .five) 7948 4 = true := by decide +kernel
private theorem five7952 : run (JointEval.check .five) 7952 4 = true := by decide +kernel
private theorem five7956 : run (JointEval.check .five) 7956 4 = true := by decide +kernel
private theorem five7960 : run (JointEval.check .five) 7960 4 = true := by decide +kernel
private theorem five7964 : run (JointEval.check .five) 7964 4 = true := by decide +kernel
private theorem five7968 : run (JointEval.check .five) 7968 4 = true := by decide +kernel
private theorem five7972 : run (JointEval.check .five) 7972 4 = true := by decide +kernel
private theorem five7976 : run (JointEval.check .five) 7976 4 = true := by decide +kernel
private theorem five7980 : run (JointEval.check .five) 7980 4 = true := by decide +kernel
private theorem five7984 : run (JointEval.check .five) 7984 4 = true := by decide +kernel
private theorem five7988 : run (JointEval.check .five) 7988 4 = true := by decide +kernel
private theorem five7992 : run (JointEval.check .five) 7992 4 = true := by decide +kernel
private theorem five7996 : run (JointEval.check .five) 7996 4 = true := by decide +kernel
private theorem five8000 : run (JointEval.check .five) 8000 4 = true := by decide +kernel
private theorem five8004 : run (JointEval.check .five) 8004 4 = true := by decide +kernel
private theorem five8008 : run (JointEval.check .five) 8008 4 = true := by decide +kernel
private theorem five8012 : run (JointEval.check .five) 8012 4 = true := by decide +kernel
private theorem five8016 : run (JointEval.check .five) 8016 4 = true := by decide +kernel
private theorem five8020 : run (JointEval.check .five) 8020 4 = true := by decide +kernel
private theorem five8024 : run (JointEval.check .five) 8024 4 = true := by decide +kernel
private theorem five8028 : run (JointEval.check .five) 8028 4 = true := by decide +kernel
private theorem five8032 : run (JointEval.check .five) 8032 4 = true := by decide +kernel
private theorem five8036 : run (JointEval.check .five) 8036 4 = true := by decide +kernel
private theorem five8040 : run (JointEval.check .five) 8040 4 = true := by decide +kernel
private theorem five8044 : run (JointEval.check .five) 8044 4 = true := by decide +kernel
private theorem five8048 : run (JointEval.check .five) 8048 4 = true := by decide +kernel
private theorem five8052 : run (JointEval.check .five) 8052 4 = true := by decide +kernel
private theorem five8056 : run (JointEval.check .five) 8056 4 = true := by decide +kernel
private theorem five8060 : run (JointEval.check .five) 8060 4 = true := by decide +kernel
theorem five : Span (JointEval.check .five) 7936 8064 := (join (join (join (join (join (sound five7936) (sound five7940)) (join (sound five7944) (sound five7948))) (join (join (sound five7952) (sound five7956)) (join (sound five7960) (sound five7964)))) (join (join (join (sound five7968) (sound five7972)) (join (sound five7976) (sound five7980))) (join (join (sound five7984) (sound five7988)) (join (sound five7992) (sound five7996))))) (join (join (join (join (sound five8000) (sound five8004)) (join (sound five8008) (sound five8012))) (join (join (sound five8016) (sound five8020)) (join (sound five8024) (sound five8028)))) (join (join (join (sound five8032) (sound five8036)) (join (sound five8040) (sound five8044))) (join (join (sound five8048) (sound five8052)) (join (sound five8056) (sound five8060))))))
end TuranK4Minus.JointShapeChecks7.B62
