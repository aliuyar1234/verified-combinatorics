import TuranK4Minus.JointEval
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.JointShapeChecks7.B131
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five16768 : run (JointEval.check .five) 16768 4 = true := by decide +kernel
private theorem five16772 : run (JointEval.check .five) 16772 4 = true := by decide +kernel
private theorem five16776 : run (JointEval.check .five) 16776 4 = true := by decide +kernel
private theorem five16780 : run (JointEval.check .five) 16780 4 = true := by decide +kernel
private theorem five16784 : run (JointEval.check .five) 16784 4 = true := by decide +kernel
private theorem five16788 : run (JointEval.check .five) 16788 4 = true := by decide +kernel
private theorem five16792 : run (JointEval.check .five) 16792 4 = true := by decide +kernel
private theorem five16796 : run (JointEval.check .five) 16796 4 = true := by decide +kernel
private theorem five16800 : run (JointEval.check .five) 16800 4 = true := by decide +kernel
private theorem five16804 : run (JointEval.check .five) 16804 4 = true := by decide +kernel
private theorem five16808 : run (JointEval.check .five) 16808 4 = true := by decide +kernel
private theorem five16812 : run (JointEval.check .five) 16812 4 = true := by decide +kernel
private theorem five16816 : run (JointEval.check .five) 16816 4 = true := by decide +kernel
private theorem five16820 : run (JointEval.check .five) 16820 4 = true := by decide +kernel
private theorem five16824 : run (JointEval.check .five) 16824 4 = true := by decide +kernel
private theorem five16828 : run (JointEval.check .five) 16828 4 = true := by decide +kernel
private theorem five16832 : run (JointEval.check .five) 16832 4 = true := by decide +kernel
private theorem five16836 : run (JointEval.check .five) 16836 4 = true := by decide +kernel
private theorem five16840 : run (JointEval.check .five) 16840 4 = true := by decide +kernel
private theorem five16844 : run (JointEval.check .five) 16844 4 = true := by decide +kernel
private theorem five16848 : run (JointEval.check .five) 16848 4 = true := by decide +kernel
private theorem five16852 : run (JointEval.check .five) 16852 4 = true := by decide +kernel
private theorem five16856 : run (JointEval.check .five) 16856 4 = true := by decide +kernel
private theorem five16860 : run (JointEval.check .five) 16860 4 = true := by decide +kernel
private theorem five16864 : run (JointEval.check .five) 16864 4 = true := by decide +kernel
private theorem five16868 : run (JointEval.check .five) 16868 4 = true := by decide +kernel
private theorem five16872 : run (JointEval.check .five) 16872 4 = true := by decide +kernel
private theorem five16876 : run (JointEval.check .five) 16876 4 = true := by decide +kernel
private theorem five16880 : run (JointEval.check .five) 16880 4 = true := by decide +kernel
private theorem five16884 : run (JointEval.check .five) 16884 4 = true := by decide +kernel
private theorem five16888 : run (JointEval.check .five) 16888 4 = true := by decide +kernel
private theorem five16892 : run (JointEval.check .five) 16892 4 = true := by decide +kernel
theorem five : Span (JointEval.check .five) 16768 16896 := (join (join (join (join (join (sound five16768) (sound five16772)) (join (sound five16776) (sound five16780))) (join (join (sound five16784) (sound five16788)) (join (sound five16792) (sound five16796)))) (join (join (join (sound five16800) (sound five16804)) (join (sound five16808) (sound five16812))) (join (join (sound five16816) (sound five16820)) (join (sound five16824) (sound five16828))))) (join (join (join (join (sound five16832) (sound five16836)) (join (sound five16840) (sound five16844))) (join (join (sound five16848) (sound five16852)) (join (sound five16856) (sound five16860)))) (join (join (join (sound five16864) (sound five16868)) (join (sound five16872) (sound five16876))) (join (join (sound five16880) (sound five16884)) (join (sound five16888) (sound five16892))))))
end TuranK4Minus.JointShapeChecks7.B131
