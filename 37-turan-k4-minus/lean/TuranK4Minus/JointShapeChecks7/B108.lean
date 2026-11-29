import TuranK4Minus.JointEval
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.JointShapeChecks7.B108
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five13824 : run (JointEval.check .five) 13824 4 = true := by decide +kernel
private theorem five13828 : run (JointEval.check .five) 13828 4 = true := by decide +kernel
private theorem five13832 : run (JointEval.check .five) 13832 4 = true := by decide +kernel
private theorem five13836 : run (JointEval.check .five) 13836 4 = true := by decide +kernel
private theorem five13840 : run (JointEval.check .five) 13840 4 = true := by decide +kernel
private theorem five13844 : run (JointEval.check .five) 13844 4 = true := by decide +kernel
private theorem five13848 : run (JointEval.check .five) 13848 4 = true := by decide +kernel
private theorem five13852 : run (JointEval.check .five) 13852 4 = true := by decide +kernel
private theorem five13856 : run (JointEval.check .five) 13856 4 = true := by decide +kernel
private theorem five13860 : run (JointEval.check .five) 13860 4 = true := by decide +kernel
private theorem five13864 : run (JointEval.check .five) 13864 4 = true := by decide +kernel
private theorem five13868 : run (JointEval.check .five) 13868 4 = true := by decide +kernel
private theorem five13872 : run (JointEval.check .five) 13872 4 = true := by decide +kernel
private theorem five13876 : run (JointEval.check .five) 13876 4 = true := by decide +kernel
private theorem five13880 : run (JointEval.check .five) 13880 4 = true := by decide +kernel
private theorem five13884 : run (JointEval.check .five) 13884 4 = true := by decide +kernel
private theorem five13888 : run (JointEval.check .five) 13888 4 = true := by decide +kernel
private theorem five13892 : run (JointEval.check .five) 13892 4 = true := by decide +kernel
private theorem five13896 : run (JointEval.check .five) 13896 4 = true := by decide +kernel
private theorem five13900 : run (JointEval.check .five) 13900 4 = true := by decide +kernel
private theorem five13904 : run (JointEval.check .five) 13904 4 = true := by decide +kernel
private theorem five13908 : run (JointEval.check .five) 13908 4 = true := by decide +kernel
private theorem five13912 : run (JointEval.check .five) 13912 4 = true := by decide +kernel
private theorem five13916 : run (JointEval.check .five) 13916 4 = true := by decide +kernel
private theorem five13920 : run (JointEval.check .five) 13920 4 = true := by decide +kernel
private theorem five13924 : run (JointEval.check .five) 13924 4 = true := by decide +kernel
private theorem five13928 : run (JointEval.check .five) 13928 4 = true := by decide +kernel
private theorem five13932 : run (JointEval.check .five) 13932 4 = true := by decide +kernel
private theorem five13936 : run (JointEval.check .five) 13936 4 = true := by decide +kernel
private theorem five13940 : run (JointEval.check .five) 13940 4 = true := by decide +kernel
private theorem five13944 : run (JointEval.check .five) 13944 4 = true := by decide +kernel
private theorem five13948 : run (JointEval.check .five) 13948 4 = true := by decide +kernel
theorem five : Span (JointEval.check .five) 13824 13952 := (join (join (join (join (join (sound five13824) (sound five13828)) (join (sound five13832) (sound five13836))) (join (join (sound five13840) (sound five13844)) (join (sound five13848) (sound five13852)))) (join (join (join (sound five13856) (sound five13860)) (join (sound five13864) (sound five13868))) (join (join (sound five13872) (sound five13876)) (join (sound five13880) (sound five13884))))) (join (join (join (join (sound five13888) (sound five13892)) (join (sound five13896) (sound five13900))) (join (join (sound five13904) (sound five13908)) (join (sound five13912) (sound five13916)))) (join (join (join (sound five13920) (sound five13924)) (join (sound five13928) (sound five13932))) (join (join (sound five13936) (sound five13940)) (join (sound five13944) (sound five13948))))))
end TuranK4Minus.JointShapeChecks7.B108
