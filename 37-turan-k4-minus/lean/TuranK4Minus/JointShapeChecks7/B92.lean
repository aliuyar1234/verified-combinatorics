import TuranK4Minus.JointEval
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.JointShapeChecks7.B92
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five11776 : run (JointEval.check .five) 11776 4 = true := by decide +kernel
private theorem five11780 : run (JointEval.check .five) 11780 4 = true := by decide +kernel
private theorem five11784 : run (JointEval.check .five) 11784 4 = true := by decide +kernel
private theorem five11788 : run (JointEval.check .five) 11788 4 = true := by decide +kernel
private theorem five11792 : run (JointEval.check .five) 11792 4 = true := by decide +kernel
private theorem five11796 : run (JointEval.check .five) 11796 4 = true := by decide +kernel
private theorem five11800 : run (JointEval.check .five) 11800 4 = true := by decide +kernel
private theorem five11804 : run (JointEval.check .five) 11804 4 = true := by decide +kernel
private theorem five11808 : run (JointEval.check .five) 11808 4 = true := by decide +kernel
private theorem five11812 : run (JointEval.check .five) 11812 4 = true := by decide +kernel
private theorem five11816 : run (JointEval.check .five) 11816 4 = true := by decide +kernel
private theorem five11820 : run (JointEval.check .five) 11820 4 = true := by decide +kernel
private theorem five11824 : run (JointEval.check .five) 11824 4 = true := by decide +kernel
private theorem five11828 : run (JointEval.check .five) 11828 4 = true := by decide +kernel
private theorem five11832 : run (JointEval.check .five) 11832 4 = true := by decide +kernel
private theorem five11836 : run (JointEval.check .five) 11836 4 = true := by decide +kernel
private theorem five11840 : run (JointEval.check .five) 11840 4 = true := by decide +kernel
private theorem five11844 : run (JointEval.check .five) 11844 4 = true := by decide +kernel
private theorem five11848 : run (JointEval.check .five) 11848 4 = true := by decide +kernel
private theorem five11852 : run (JointEval.check .five) 11852 4 = true := by decide +kernel
private theorem five11856 : run (JointEval.check .five) 11856 4 = true := by decide +kernel
private theorem five11860 : run (JointEval.check .five) 11860 4 = true := by decide +kernel
private theorem five11864 : run (JointEval.check .five) 11864 4 = true := by decide +kernel
private theorem five11868 : run (JointEval.check .five) 11868 4 = true := by decide +kernel
private theorem five11872 : run (JointEval.check .five) 11872 4 = true := by decide +kernel
private theorem five11876 : run (JointEval.check .five) 11876 4 = true := by decide +kernel
private theorem five11880 : run (JointEval.check .five) 11880 4 = true := by decide +kernel
private theorem five11884 : run (JointEval.check .five) 11884 4 = true := by decide +kernel
private theorem five11888 : run (JointEval.check .five) 11888 4 = true := by decide +kernel
private theorem five11892 : run (JointEval.check .five) 11892 4 = true := by decide +kernel
private theorem five11896 : run (JointEval.check .five) 11896 4 = true := by decide +kernel
private theorem five11900 : run (JointEval.check .five) 11900 4 = true := by decide +kernel
theorem five : Span (JointEval.check .five) 11776 11904 := (join (join (join (join (join (sound five11776) (sound five11780)) (join (sound five11784) (sound five11788))) (join (join (sound five11792) (sound five11796)) (join (sound five11800) (sound five11804)))) (join (join (join (sound five11808) (sound five11812)) (join (sound five11816) (sound five11820))) (join (join (sound five11824) (sound five11828)) (join (sound five11832) (sound five11836))))) (join (join (join (join (sound five11840) (sound five11844)) (join (sound five11848) (sound five11852))) (join (join (sound five11856) (sound five11860)) (join (sound five11864) (sound five11868)))) (join (join (join (sound five11872) (sound five11876)) (join (sound five11880) (sound five11884))) (join (join (sound five11888) (sound five11892)) (join (sound five11896) (sound five11900))))))
end TuranK4Minus.JointShapeChecks7.B92
