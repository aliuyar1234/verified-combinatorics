import TuranK4Minus.JointEval
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.JointShapeChecks7.B132
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five16896 : run (JointEval.check .five) 16896 4 = true := by decide +kernel
private theorem five16900 : run (JointEval.check .five) 16900 4 = true := by decide +kernel
private theorem five16904 : run (JointEval.check .five) 16904 4 = true := by decide +kernel
private theorem five16908 : run (JointEval.check .five) 16908 4 = true := by decide +kernel
private theorem five16912 : run (JointEval.check .five) 16912 4 = true := by decide +kernel
private theorem five16916 : run (JointEval.check .five) 16916 4 = true := by decide +kernel
private theorem five16920 : run (JointEval.check .five) 16920 4 = true := by decide +kernel
private theorem five16924 : run (JointEval.check .five) 16924 4 = true := by decide +kernel
private theorem five16928 : run (JointEval.check .five) 16928 4 = true := by decide +kernel
private theorem five16932 : run (JointEval.check .five) 16932 4 = true := by decide +kernel
private theorem five16936 : run (JointEval.check .five) 16936 4 = true := by decide +kernel
private theorem five16940 : run (JointEval.check .five) 16940 4 = true := by decide +kernel
private theorem five16944 : run (JointEval.check .five) 16944 4 = true := by decide +kernel
private theorem five16948 : run (JointEval.check .five) 16948 4 = true := by decide +kernel
private theorem five16952 : run (JointEval.check .five) 16952 4 = true := by decide +kernel
private theorem five16956 : run (JointEval.check .five) 16956 4 = true := by decide +kernel
private theorem five16960 : run (JointEval.check .five) 16960 4 = true := by decide +kernel
private theorem five16964 : run (JointEval.check .five) 16964 4 = true := by decide +kernel
private theorem five16968 : run (JointEval.check .five) 16968 4 = true := by decide +kernel
private theorem five16972 : run (JointEval.check .five) 16972 4 = true := by decide +kernel
private theorem five16976 : run (JointEval.check .five) 16976 4 = true := by decide +kernel
private theorem five16980 : run (JointEval.check .five) 16980 4 = true := by decide +kernel
private theorem five16984 : run (JointEval.check .five) 16984 4 = true := by decide +kernel
private theorem five16988 : run (JointEval.check .five) 16988 4 = true := by decide +kernel
private theorem five16992 : run (JointEval.check .five) 16992 4 = true := by decide +kernel
private theorem five16996 : run (JointEval.check .five) 16996 4 = true := by decide +kernel
private theorem five17000 : run (JointEval.check .five) 17000 4 = true := by decide +kernel
private theorem five17004 : run (JointEval.check .five) 17004 4 = true := by decide +kernel
private theorem five17008 : run (JointEval.check .five) 17008 4 = true := by decide +kernel
private theorem five17012 : run (JointEval.check .five) 17012 4 = true := by decide +kernel
private theorem five17016 : run (JointEval.check .five) 17016 4 = true := by decide +kernel
private theorem five17020 : run (JointEval.check .five) 17020 4 = true := by decide +kernel
theorem five : Span (JointEval.check .five) 16896 17024 := (join (join (join (join (join (sound five16896) (sound five16900)) (join (sound five16904) (sound five16908))) (join (join (sound five16912) (sound five16916)) (join (sound five16920) (sound five16924)))) (join (join (join (sound five16928) (sound five16932)) (join (sound five16936) (sound five16940))) (join (join (sound five16944) (sound five16948)) (join (sound five16952) (sound five16956))))) (join (join (join (join (sound five16960) (sound five16964)) (join (sound five16968) (sound five16972))) (join (join (sound five16976) (sound five16980)) (join (sound five16984) (sound five16988)))) (join (join (join (sound five16992) (sound five16996)) (join (sound five17000) (sound five17004))) (join (join (sound five17008) (sound five17012)) (join (sound five17016) (sound five17020))))))
end TuranK4Minus.JointShapeChecks7.B132
