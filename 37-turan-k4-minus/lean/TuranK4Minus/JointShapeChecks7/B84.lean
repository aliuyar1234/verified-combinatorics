import TuranK4Minus.JointEval
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.JointShapeChecks7.B84
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five10752 : run (JointEval.check .five) 10752 4 = true := by decide +kernel
private theorem five10756 : run (JointEval.check .five) 10756 4 = true := by decide +kernel
private theorem five10760 : run (JointEval.check .five) 10760 4 = true := by decide +kernel
private theorem five10764 : run (JointEval.check .five) 10764 4 = true := by decide +kernel
private theorem five10768 : run (JointEval.check .five) 10768 4 = true := by decide +kernel
private theorem five10772 : run (JointEval.check .five) 10772 4 = true := by decide +kernel
private theorem five10776 : run (JointEval.check .five) 10776 4 = true := by decide +kernel
private theorem five10780 : run (JointEval.check .five) 10780 4 = true := by decide +kernel
private theorem five10784 : run (JointEval.check .five) 10784 4 = true := by decide +kernel
private theorem five10788 : run (JointEval.check .five) 10788 4 = true := by decide +kernel
private theorem five10792 : run (JointEval.check .five) 10792 4 = true := by decide +kernel
private theorem five10796 : run (JointEval.check .five) 10796 4 = true := by decide +kernel
private theorem five10800 : run (JointEval.check .five) 10800 4 = true := by decide +kernel
private theorem five10804 : run (JointEval.check .five) 10804 4 = true := by decide +kernel
private theorem five10808 : run (JointEval.check .five) 10808 4 = true := by decide +kernel
private theorem five10812 : run (JointEval.check .five) 10812 4 = true := by decide +kernel
private theorem five10816 : run (JointEval.check .five) 10816 4 = true := by decide +kernel
private theorem five10820 : run (JointEval.check .five) 10820 4 = true := by decide +kernel
private theorem five10824 : run (JointEval.check .five) 10824 4 = true := by decide +kernel
private theorem five10828 : run (JointEval.check .five) 10828 4 = true := by decide +kernel
private theorem five10832 : run (JointEval.check .five) 10832 4 = true := by decide +kernel
private theorem five10836 : run (JointEval.check .five) 10836 4 = true := by decide +kernel
private theorem five10840 : run (JointEval.check .five) 10840 4 = true := by decide +kernel
private theorem five10844 : run (JointEval.check .five) 10844 4 = true := by decide +kernel
private theorem five10848 : run (JointEval.check .five) 10848 4 = true := by decide +kernel
private theorem five10852 : run (JointEval.check .five) 10852 4 = true := by decide +kernel
private theorem five10856 : run (JointEval.check .five) 10856 4 = true := by decide +kernel
private theorem five10860 : run (JointEval.check .five) 10860 4 = true := by decide +kernel
private theorem five10864 : run (JointEval.check .five) 10864 4 = true := by decide +kernel
private theorem five10868 : run (JointEval.check .five) 10868 4 = true := by decide +kernel
private theorem five10872 : run (JointEval.check .five) 10872 4 = true := by decide +kernel
private theorem five10876 : run (JointEval.check .five) 10876 4 = true := by decide +kernel
theorem five : Span (JointEval.check .five) 10752 10880 := (join (join (join (join (join (sound five10752) (sound five10756)) (join (sound five10760) (sound five10764))) (join (join (sound five10768) (sound five10772)) (join (sound five10776) (sound five10780)))) (join (join (join (sound five10784) (sound five10788)) (join (sound five10792) (sound five10796))) (join (join (sound five10800) (sound five10804)) (join (sound five10808) (sound five10812))))) (join (join (join (join (sound five10816) (sound five10820)) (join (sound five10824) (sound five10828))) (join (join (sound five10832) (sound five10836)) (join (sound five10840) (sound five10844)))) (join (join (join (sound five10848) (sound five10852)) (join (sound five10856) (sound five10860))) (join (join (sound five10864) (sound five10868)) (join (sound five10872) (sound five10876))))))
end TuranK4Minus.JointShapeChecks7.B84
