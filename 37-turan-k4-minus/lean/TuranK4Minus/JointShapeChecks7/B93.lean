import TuranK4Minus.JointEval
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.JointShapeChecks7.B93
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five11904 : run (JointEval.check .five) 11904 4 = true := by decide +kernel
private theorem five11908 : run (JointEval.check .five) 11908 4 = true := by decide +kernel
private theorem five11912 : run (JointEval.check .five) 11912 4 = true := by decide +kernel
private theorem five11916 : run (JointEval.check .five) 11916 4 = true := by decide +kernel
private theorem five11920 : run (JointEval.check .five) 11920 4 = true := by decide +kernel
private theorem five11924 : run (JointEval.check .five) 11924 4 = true := by decide +kernel
private theorem five11928 : run (JointEval.check .five) 11928 4 = true := by decide +kernel
private theorem five11932 : run (JointEval.check .five) 11932 4 = true := by decide +kernel
private theorem five11936 : run (JointEval.check .five) 11936 4 = true := by decide +kernel
private theorem five11940 : run (JointEval.check .five) 11940 4 = true := by decide +kernel
private theorem five11944 : run (JointEval.check .five) 11944 4 = true := by decide +kernel
private theorem five11948 : run (JointEval.check .five) 11948 4 = true := by decide +kernel
private theorem five11952 : run (JointEval.check .five) 11952 4 = true := by decide +kernel
private theorem five11956 : run (JointEval.check .five) 11956 4 = true := by decide +kernel
private theorem five11960 : run (JointEval.check .five) 11960 4 = true := by decide +kernel
private theorem five11964 : run (JointEval.check .five) 11964 4 = true := by decide +kernel
private theorem five11968 : run (JointEval.check .five) 11968 4 = true := by decide +kernel
private theorem five11972 : run (JointEval.check .five) 11972 4 = true := by decide +kernel
private theorem five11976 : run (JointEval.check .five) 11976 4 = true := by decide +kernel
private theorem five11980 : run (JointEval.check .five) 11980 4 = true := by decide +kernel
private theorem five11984 : run (JointEval.check .five) 11984 4 = true := by decide +kernel
private theorem five11988 : run (JointEval.check .five) 11988 4 = true := by decide +kernel
private theorem five11992 : run (JointEval.check .five) 11992 4 = true := by decide +kernel
private theorem five11996 : run (JointEval.check .five) 11996 4 = true := by decide +kernel
private theorem five12000 : run (JointEval.check .five) 12000 4 = true := by decide +kernel
private theorem five12004 : run (JointEval.check .five) 12004 4 = true := by decide +kernel
private theorem five12008 : run (JointEval.check .five) 12008 4 = true := by decide +kernel
private theorem five12012 : run (JointEval.check .five) 12012 4 = true := by decide +kernel
private theorem five12016 : run (JointEval.check .five) 12016 4 = true := by decide +kernel
private theorem five12020 : run (JointEval.check .five) 12020 4 = true := by decide +kernel
private theorem five12024 : run (JointEval.check .five) 12024 4 = true := by decide +kernel
private theorem five12028 : run (JointEval.check .five) 12028 4 = true := by decide +kernel
theorem five : Span (JointEval.check .five) 11904 12032 := (join (join (join (join (join (sound five11904) (sound five11908)) (join (sound five11912) (sound five11916))) (join (join (sound five11920) (sound five11924)) (join (sound five11928) (sound five11932)))) (join (join (join (sound five11936) (sound five11940)) (join (sound five11944) (sound five11948))) (join (join (sound five11952) (sound five11956)) (join (sound five11960) (sound five11964))))) (join (join (join (join (sound five11968) (sound five11972)) (join (sound five11976) (sound five11980))) (join (join (sound five11984) (sound five11988)) (join (sound five11992) (sound five11996)))) (join (join (join (sound five12000) (sound five12004)) (join (sound five12008) (sound five12012))) (join (join (sound five12016) (sound five12020)) (join (sound five12024) (sound five12028))))))
end TuranK4Minus.JointShapeChecks7.B93
