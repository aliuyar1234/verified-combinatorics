import TuranK4Minus.JointEval
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.JointShapeChecks7.B39
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five4992 : run (JointEval.check .five) 4992 4 = true := by decide +kernel
private theorem five4996 : run (JointEval.check .five) 4996 4 = true := by decide +kernel
private theorem five5000 : run (JointEval.check .five) 5000 4 = true := by decide +kernel
private theorem five5004 : run (JointEval.check .five) 5004 4 = true := by decide +kernel
private theorem five5008 : run (JointEval.check .five) 5008 4 = true := by decide +kernel
private theorem five5012 : run (JointEval.check .five) 5012 4 = true := by decide +kernel
private theorem five5016 : run (JointEval.check .five) 5016 4 = true := by decide +kernel
private theorem five5020 : run (JointEval.check .five) 5020 4 = true := by decide +kernel
private theorem five5024 : run (JointEval.check .five) 5024 4 = true := by decide +kernel
private theorem five5028 : run (JointEval.check .five) 5028 4 = true := by decide +kernel
private theorem five5032 : run (JointEval.check .five) 5032 4 = true := by decide +kernel
private theorem five5036 : run (JointEval.check .five) 5036 4 = true := by decide +kernel
private theorem five5040 : run (JointEval.check .five) 5040 4 = true := by decide +kernel
private theorem five5044 : run (JointEval.check .five) 5044 4 = true := by decide +kernel
private theorem five5048 : run (JointEval.check .five) 5048 4 = true := by decide +kernel
private theorem five5052 : run (JointEval.check .five) 5052 4 = true := by decide +kernel
private theorem five5056 : run (JointEval.check .five) 5056 4 = true := by decide +kernel
private theorem five5060 : run (JointEval.check .five) 5060 4 = true := by decide +kernel
private theorem five5064 : run (JointEval.check .five) 5064 4 = true := by decide +kernel
private theorem five5068 : run (JointEval.check .five) 5068 4 = true := by decide +kernel
private theorem five5072 : run (JointEval.check .five) 5072 4 = true := by decide +kernel
private theorem five5076 : run (JointEval.check .five) 5076 4 = true := by decide +kernel
private theorem five5080 : run (JointEval.check .five) 5080 4 = true := by decide +kernel
private theorem five5084 : run (JointEval.check .five) 5084 4 = true := by decide +kernel
private theorem five5088 : run (JointEval.check .five) 5088 4 = true := by decide +kernel
private theorem five5092 : run (JointEval.check .five) 5092 4 = true := by decide +kernel
private theorem five5096 : run (JointEval.check .five) 5096 4 = true := by decide +kernel
private theorem five5100 : run (JointEval.check .five) 5100 4 = true := by decide +kernel
private theorem five5104 : run (JointEval.check .five) 5104 4 = true := by decide +kernel
private theorem five5108 : run (JointEval.check .five) 5108 4 = true := by decide +kernel
private theorem five5112 : run (JointEval.check .five) 5112 4 = true := by decide +kernel
private theorem five5116 : run (JointEval.check .five) 5116 4 = true := by decide +kernel
theorem five : Span (JointEval.check .five) 4992 5120 := (join (join (join (join (join (sound five4992) (sound five4996)) (join (sound five5000) (sound five5004))) (join (join (sound five5008) (sound five5012)) (join (sound five5016) (sound five5020)))) (join (join (join (sound five5024) (sound five5028)) (join (sound five5032) (sound five5036))) (join (join (sound five5040) (sound five5044)) (join (sound five5048) (sound five5052))))) (join (join (join (join (sound five5056) (sound five5060)) (join (sound five5064) (sound five5068))) (join (join (sound five5072) (sound five5076)) (join (sound five5080) (sound five5084)))) (join (join (join (sound five5088) (sound five5092)) (join (sound five5096) (sound five5100))) (join (join (sound five5104) (sound five5108)) (join (sound five5112) (sound five5116))))))
end TuranK4Minus.JointShapeChecks7.B39
