import TuranK4Minus.JointEval
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.JointShapeChecks7.B100
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five12800 : run (JointEval.check .five) 12800 4 = true := by decide +kernel
private theorem five12804 : run (JointEval.check .five) 12804 4 = true := by decide +kernel
private theorem five12808 : run (JointEval.check .five) 12808 4 = true := by decide +kernel
private theorem five12812 : run (JointEval.check .five) 12812 4 = true := by decide +kernel
private theorem five12816 : run (JointEval.check .five) 12816 4 = true := by decide +kernel
private theorem five12820 : run (JointEval.check .five) 12820 4 = true := by decide +kernel
private theorem five12824 : run (JointEval.check .five) 12824 4 = true := by decide +kernel
private theorem five12828 : run (JointEval.check .five) 12828 4 = true := by decide +kernel
private theorem five12832 : run (JointEval.check .five) 12832 4 = true := by decide +kernel
private theorem five12836 : run (JointEval.check .five) 12836 4 = true := by decide +kernel
private theorem five12840 : run (JointEval.check .five) 12840 4 = true := by decide +kernel
private theorem five12844 : run (JointEval.check .five) 12844 4 = true := by decide +kernel
private theorem five12848 : run (JointEval.check .five) 12848 4 = true := by decide +kernel
private theorem five12852 : run (JointEval.check .five) 12852 4 = true := by decide +kernel
private theorem five12856 : run (JointEval.check .five) 12856 4 = true := by decide +kernel
private theorem five12860 : run (JointEval.check .five) 12860 4 = true := by decide +kernel
private theorem five12864 : run (JointEval.check .five) 12864 4 = true := by decide +kernel
private theorem five12868 : run (JointEval.check .five) 12868 4 = true := by decide +kernel
private theorem five12872 : run (JointEval.check .five) 12872 4 = true := by decide +kernel
private theorem five12876 : run (JointEval.check .five) 12876 4 = true := by decide +kernel
private theorem five12880 : run (JointEval.check .five) 12880 4 = true := by decide +kernel
private theorem five12884 : run (JointEval.check .five) 12884 4 = true := by decide +kernel
private theorem five12888 : run (JointEval.check .five) 12888 4 = true := by decide +kernel
private theorem five12892 : run (JointEval.check .five) 12892 4 = true := by decide +kernel
private theorem five12896 : run (JointEval.check .five) 12896 4 = true := by decide +kernel
private theorem five12900 : run (JointEval.check .five) 12900 4 = true := by decide +kernel
private theorem five12904 : run (JointEval.check .five) 12904 4 = true := by decide +kernel
private theorem five12908 : run (JointEval.check .five) 12908 4 = true := by decide +kernel
private theorem five12912 : run (JointEval.check .five) 12912 4 = true := by decide +kernel
private theorem five12916 : run (JointEval.check .five) 12916 4 = true := by decide +kernel
private theorem five12920 : run (JointEval.check .five) 12920 4 = true := by decide +kernel
private theorem five12924 : run (JointEval.check .five) 12924 4 = true := by decide +kernel
theorem five : Span (JointEval.check .five) 12800 12928 := (join (join (join (join (join (sound five12800) (sound five12804)) (join (sound five12808) (sound five12812))) (join (join (sound five12816) (sound five12820)) (join (sound five12824) (sound five12828)))) (join (join (join (sound five12832) (sound five12836)) (join (sound five12840) (sound five12844))) (join (join (sound five12848) (sound five12852)) (join (sound five12856) (sound five12860))))) (join (join (join (join (sound five12864) (sound five12868)) (join (sound five12872) (sound five12876))) (join (join (sound five12880) (sound five12884)) (join (sound five12888) (sound five12892)))) (join (join (join (sound five12896) (sound five12900)) (join (sound five12904) (sound five12908))) (join (join (sound five12912) (sound five12916)) (join (sound five12920) (sound five12924))))))
end TuranK4Minus.JointShapeChecks7.B100
