import TuranK4Minus.JointEval
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.JointShapeChecks7.B101
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five12928 : run (JointEval.check .five) 12928 4 = true := by decide +kernel
private theorem five12932 : run (JointEval.check .five) 12932 4 = true := by decide +kernel
private theorem five12936 : run (JointEval.check .five) 12936 4 = true := by decide +kernel
private theorem five12940 : run (JointEval.check .five) 12940 4 = true := by decide +kernel
private theorem five12944 : run (JointEval.check .five) 12944 4 = true := by decide +kernel
private theorem five12948 : run (JointEval.check .five) 12948 4 = true := by decide +kernel
private theorem five12952 : run (JointEval.check .five) 12952 4 = true := by decide +kernel
private theorem five12956 : run (JointEval.check .five) 12956 4 = true := by decide +kernel
private theorem five12960 : run (JointEval.check .five) 12960 4 = true := by decide +kernel
private theorem five12964 : run (JointEval.check .five) 12964 4 = true := by decide +kernel
private theorem five12968 : run (JointEval.check .five) 12968 4 = true := by decide +kernel
private theorem five12972 : run (JointEval.check .five) 12972 4 = true := by decide +kernel
private theorem five12976 : run (JointEval.check .five) 12976 4 = true := by decide +kernel
private theorem five12980 : run (JointEval.check .five) 12980 4 = true := by decide +kernel
private theorem five12984 : run (JointEval.check .five) 12984 4 = true := by decide +kernel
private theorem five12988 : run (JointEval.check .five) 12988 4 = true := by decide +kernel
private theorem five12992 : run (JointEval.check .five) 12992 4 = true := by decide +kernel
private theorem five12996 : run (JointEval.check .five) 12996 4 = true := by decide +kernel
private theorem five13000 : run (JointEval.check .five) 13000 4 = true := by decide +kernel
private theorem five13004 : run (JointEval.check .five) 13004 4 = true := by decide +kernel
private theorem five13008 : run (JointEval.check .five) 13008 4 = true := by decide +kernel
private theorem five13012 : run (JointEval.check .five) 13012 4 = true := by decide +kernel
private theorem five13016 : run (JointEval.check .five) 13016 4 = true := by decide +kernel
private theorem five13020 : run (JointEval.check .five) 13020 4 = true := by decide +kernel
private theorem five13024 : run (JointEval.check .five) 13024 4 = true := by decide +kernel
private theorem five13028 : run (JointEval.check .five) 13028 4 = true := by decide +kernel
private theorem five13032 : run (JointEval.check .five) 13032 4 = true := by decide +kernel
private theorem five13036 : run (JointEval.check .five) 13036 4 = true := by decide +kernel
private theorem five13040 : run (JointEval.check .five) 13040 4 = true := by decide +kernel
private theorem five13044 : run (JointEval.check .five) 13044 4 = true := by decide +kernel
private theorem five13048 : run (JointEval.check .five) 13048 4 = true := by decide +kernel
private theorem five13052 : run (JointEval.check .five) 13052 4 = true := by decide +kernel
theorem five : Span (JointEval.check .five) 12928 13056 := (join (join (join (join (join (sound five12928) (sound five12932)) (join (sound five12936) (sound five12940))) (join (join (sound five12944) (sound five12948)) (join (sound five12952) (sound five12956)))) (join (join (join (sound five12960) (sound five12964)) (join (sound five12968) (sound five12972))) (join (join (sound five12976) (sound five12980)) (join (sound five12984) (sound five12988))))) (join (join (join (join (sound five12992) (sound five12996)) (join (sound five13000) (sound five13004))) (join (join (sound five13008) (sound five13012)) (join (sound five13016) (sound five13020)))) (join (join (join (sound five13024) (sound five13028)) (join (sound five13032) (sound five13036))) (join (join (sound five13040) (sound five13044)) (join (sound five13048) (sound five13052))))))
end TuranK4Minus.JointShapeChecks7.B101
