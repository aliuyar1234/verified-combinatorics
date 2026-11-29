import TuranK4Minus.JointEval
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.JointShapeChecks7.B30
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five3840 : run (JointEval.check .five) 3840 4 = true := by decide +kernel
private theorem five3844 : run (JointEval.check .five) 3844 4 = true := by decide +kernel
private theorem five3848 : run (JointEval.check .five) 3848 4 = true := by decide +kernel
private theorem five3852 : run (JointEval.check .five) 3852 4 = true := by decide +kernel
private theorem five3856 : run (JointEval.check .five) 3856 4 = true := by decide +kernel
private theorem five3860 : run (JointEval.check .five) 3860 4 = true := by decide +kernel
private theorem five3864 : run (JointEval.check .five) 3864 4 = true := by decide +kernel
private theorem five3868 : run (JointEval.check .five) 3868 4 = true := by decide +kernel
private theorem five3872 : run (JointEval.check .five) 3872 4 = true := by decide +kernel
private theorem five3876 : run (JointEval.check .five) 3876 4 = true := by decide +kernel
private theorem five3880 : run (JointEval.check .five) 3880 4 = true := by decide +kernel
private theorem five3884 : run (JointEval.check .five) 3884 4 = true := by decide +kernel
private theorem five3888 : run (JointEval.check .five) 3888 4 = true := by decide +kernel
private theorem five3892 : run (JointEval.check .five) 3892 4 = true := by decide +kernel
private theorem five3896 : run (JointEval.check .five) 3896 4 = true := by decide +kernel
private theorem five3900 : run (JointEval.check .five) 3900 4 = true := by decide +kernel
private theorem five3904 : run (JointEval.check .five) 3904 4 = true := by decide +kernel
private theorem five3908 : run (JointEval.check .five) 3908 4 = true := by decide +kernel
private theorem five3912 : run (JointEval.check .five) 3912 4 = true := by decide +kernel
private theorem five3916 : run (JointEval.check .five) 3916 4 = true := by decide +kernel
private theorem five3920 : run (JointEval.check .five) 3920 4 = true := by decide +kernel
private theorem five3924 : run (JointEval.check .five) 3924 4 = true := by decide +kernel
private theorem five3928 : run (JointEval.check .five) 3928 4 = true := by decide +kernel
private theorem five3932 : run (JointEval.check .five) 3932 4 = true := by decide +kernel
private theorem five3936 : run (JointEval.check .five) 3936 4 = true := by decide +kernel
private theorem five3940 : run (JointEval.check .five) 3940 4 = true := by decide +kernel
private theorem five3944 : run (JointEval.check .five) 3944 4 = true := by decide +kernel
private theorem five3948 : run (JointEval.check .five) 3948 4 = true := by decide +kernel
private theorem five3952 : run (JointEval.check .five) 3952 4 = true := by decide +kernel
private theorem five3956 : run (JointEval.check .five) 3956 4 = true := by decide +kernel
private theorem five3960 : run (JointEval.check .five) 3960 4 = true := by decide +kernel
private theorem five3964 : run (JointEval.check .five) 3964 4 = true := by decide +kernel
theorem five : Span (JointEval.check .five) 3840 3968 := (join (join (join (join (join (sound five3840) (sound five3844)) (join (sound five3848) (sound five3852))) (join (join (sound five3856) (sound five3860)) (join (sound five3864) (sound five3868)))) (join (join (join (sound five3872) (sound five3876)) (join (sound five3880) (sound five3884))) (join (join (sound five3888) (sound five3892)) (join (sound five3896) (sound five3900))))) (join (join (join (join (sound five3904) (sound five3908)) (join (sound five3912) (sound five3916))) (join (join (sound five3920) (sound five3924)) (join (sound five3928) (sound five3932)))) (join (join (join (sound five3936) (sound five3940)) (join (sound five3944) (sound five3948))) (join (join (sound five3952) (sound five3956)) (join (sound five3960) (sound five3964))))))
end TuranK4Minus.JointShapeChecks7.B30
