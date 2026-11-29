import TuranK4Minus.JointEval
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.JointShapeChecks7.B61
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five7808 : run (JointEval.check .five) 7808 4 = true := by decide +kernel
private theorem five7812 : run (JointEval.check .five) 7812 4 = true := by decide +kernel
private theorem five7816 : run (JointEval.check .five) 7816 4 = true := by decide +kernel
private theorem five7820 : run (JointEval.check .five) 7820 4 = true := by decide +kernel
private theorem five7824 : run (JointEval.check .five) 7824 4 = true := by decide +kernel
private theorem five7828 : run (JointEval.check .five) 7828 4 = true := by decide +kernel
private theorem five7832 : run (JointEval.check .five) 7832 4 = true := by decide +kernel
private theorem five7836 : run (JointEval.check .five) 7836 4 = true := by decide +kernel
private theorem five7840 : run (JointEval.check .five) 7840 4 = true := by decide +kernel
private theorem five7844 : run (JointEval.check .five) 7844 4 = true := by decide +kernel
private theorem five7848 : run (JointEval.check .five) 7848 4 = true := by decide +kernel
private theorem five7852 : run (JointEval.check .five) 7852 4 = true := by decide +kernel
private theorem five7856 : run (JointEval.check .five) 7856 4 = true := by decide +kernel
private theorem five7860 : run (JointEval.check .five) 7860 4 = true := by decide +kernel
private theorem five7864 : run (JointEval.check .five) 7864 4 = true := by decide +kernel
private theorem five7868 : run (JointEval.check .five) 7868 4 = true := by decide +kernel
private theorem five7872 : run (JointEval.check .five) 7872 4 = true := by decide +kernel
private theorem five7876 : run (JointEval.check .five) 7876 4 = true := by decide +kernel
private theorem five7880 : run (JointEval.check .five) 7880 4 = true := by decide +kernel
private theorem five7884 : run (JointEval.check .five) 7884 4 = true := by decide +kernel
private theorem five7888 : run (JointEval.check .five) 7888 4 = true := by decide +kernel
private theorem five7892 : run (JointEval.check .five) 7892 4 = true := by decide +kernel
private theorem five7896 : run (JointEval.check .five) 7896 4 = true := by decide +kernel
private theorem five7900 : run (JointEval.check .five) 7900 4 = true := by decide +kernel
private theorem five7904 : run (JointEval.check .five) 7904 4 = true := by decide +kernel
private theorem five7908 : run (JointEval.check .five) 7908 4 = true := by decide +kernel
private theorem five7912 : run (JointEval.check .five) 7912 4 = true := by decide +kernel
private theorem five7916 : run (JointEval.check .five) 7916 4 = true := by decide +kernel
private theorem five7920 : run (JointEval.check .five) 7920 4 = true := by decide +kernel
private theorem five7924 : run (JointEval.check .five) 7924 4 = true := by decide +kernel
private theorem five7928 : run (JointEval.check .five) 7928 4 = true := by decide +kernel
private theorem five7932 : run (JointEval.check .five) 7932 4 = true := by decide +kernel
theorem five : Span (JointEval.check .five) 7808 7936 := (join (join (join (join (join (sound five7808) (sound five7812)) (join (sound five7816) (sound five7820))) (join (join (sound five7824) (sound five7828)) (join (sound five7832) (sound five7836)))) (join (join (join (sound five7840) (sound five7844)) (join (sound five7848) (sound five7852))) (join (join (sound five7856) (sound five7860)) (join (sound five7864) (sound five7868))))) (join (join (join (join (sound five7872) (sound five7876)) (join (sound five7880) (sound five7884))) (join (join (sound five7888) (sound five7892)) (join (sound five7896) (sound five7900)))) (join (join (join (sound five7904) (sound five7908)) (join (sound five7912) (sound five7916))) (join (join (sound five7920) (sound five7924)) (join (sound five7928) (sound five7932))))))
end TuranK4Minus.JointShapeChecks7.B61
