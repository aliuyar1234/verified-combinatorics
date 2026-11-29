import TuranK4Minus.JointEval
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.JointShapeChecks7.B124
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five15872 : run (JointEval.check .five) 15872 4 = true := by decide +kernel
private theorem five15876 : run (JointEval.check .five) 15876 4 = true := by decide +kernel
private theorem five15880 : run (JointEval.check .five) 15880 4 = true := by decide +kernel
private theorem five15884 : run (JointEval.check .five) 15884 4 = true := by decide +kernel
private theorem five15888 : run (JointEval.check .five) 15888 4 = true := by decide +kernel
private theorem five15892 : run (JointEval.check .five) 15892 4 = true := by decide +kernel
private theorem five15896 : run (JointEval.check .five) 15896 4 = true := by decide +kernel
private theorem five15900 : run (JointEval.check .five) 15900 4 = true := by decide +kernel
private theorem five15904 : run (JointEval.check .five) 15904 4 = true := by decide +kernel
private theorem five15908 : run (JointEval.check .five) 15908 4 = true := by decide +kernel
private theorem five15912 : run (JointEval.check .five) 15912 4 = true := by decide +kernel
private theorem five15916 : run (JointEval.check .five) 15916 4 = true := by decide +kernel
private theorem five15920 : run (JointEval.check .five) 15920 4 = true := by decide +kernel
private theorem five15924 : run (JointEval.check .five) 15924 4 = true := by decide +kernel
private theorem five15928 : run (JointEval.check .five) 15928 4 = true := by decide +kernel
private theorem five15932 : run (JointEval.check .five) 15932 4 = true := by decide +kernel
private theorem five15936 : run (JointEval.check .five) 15936 4 = true := by decide +kernel
private theorem five15940 : run (JointEval.check .five) 15940 4 = true := by decide +kernel
private theorem five15944 : run (JointEval.check .five) 15944 4 = true := by decide +kernel
private theorem five15948 : run (JointEval.check .five) 15948 4 = true := by decide +kernel
private theorem five15952 : run (JointEval.check .five) 15952 4 = true := by decide +kernel
private theorem five15956 : run (JointEval.check .five) 15956 4 = true := by decide +kernel
private theorem five15960 : run (JointEval.check .five) 15960 4 = true := by decide +kernel
private theorem five15964 : run (JointEval.check .five) 15964 4 = true := by decide +kernel
private theorem five15968 : run (JointEval.check .five) 15968 4 = true := by decide +kernel
private theorem five15972 : run (JointEval.check .five) 15972 4 = true := by decide +kernel
private theorem five15976 : run (JointEval.check .five) 15976 4 = true := by decide +kernel
private theorem five15980 : run (JointEval.check .five) 15980 4 = true := by decide +kernel
private theorem five15984 : run (JointEval.check .five) 15984 4 = true := by decide +kernel
private theorem five15988 : run (JointEval.check .five) 15988 4 = true := by decide +kernel
private theorem five15992 : run (JointEval.check .five) 15992 4 = true := by decide +kernel
private theorem five15996 : run (JointEval.check .five) 15996 4 = true := by decide +kernel
theorem five : Span (JointEval.check .five) 15872 16000 := (join (join (join (join (join (sound five15872) (sound five15876)) (join (sound five15880) (sound five15884))) (join (join (sound five15888) (sound five15892)) (join (sound five15896) (sound five15900)))) (join (join (join (sound five15904) (sound five15908)) (join (sound five15912) (sound five15916))) (join (join (sound five15920) (sound five15924)) (join (sound five15928) (sound five15932))))) (join (join (join (join (sound five15936) (sound five15940)) (join (sound five15944) (sound five15948))) (join (join (sound five15952) (sound five15956)) (join (sound five15960) (sound five15964)))) (join (join (join (sound five15968) (sound five15972)) (join (sound five15976) (sound five15980))) (join (join (sound five15984) (sound five15988)) (join (sound five15992) (sound five15996))))))
end TuranK4Minus.JointShapeChecks7.B124
