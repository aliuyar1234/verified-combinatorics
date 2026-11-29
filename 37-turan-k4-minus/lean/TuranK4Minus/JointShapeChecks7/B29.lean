import TuranK4Minus.JointEval
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.JointShapeChecks7.B29
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five3712 : run (JointEval.check .five) 3712 4 = true := by decide +kernel
private theorem five3716 : run (JointEval.check .five) 3716 4 = true := by decide +kernel
private theorem five3720 : run (JointEval.check .five) 3720 4 = true := by decide +kernel
private theorem five3724 : run (JointEval.check .five) 3724 4 = true := by decide +kernel
private theorem five3728 : run (JointEval.check .five) 3728 4 = true := by decide +kernel
private theorem five3732 : run (JointEval.check .five) 3732 4 = true := by decide +kernel
private theorem five3736 : run (JointEval.check .five) 3736 4 = true := by decide +kernel
private theorem five3740 : run (JointEval.check .five) 3740 4 = true := by decide +kernel
private theorem five3744 : run (JointEval.check .five) 3744 4 = true := by decide +kernel
private theorem five3748 : run (JointEval.check .five) 3748 4 = true := by decide +kernel
private theorem five3752 : run (JointEval.check .five) 3752 4 = true := by decide +kernel
private theorem five3756 : run (JointEval.check .five) 3756 4 = true := by decide +kernel
private theorem five3760 : run (JointEval.check .five) 3760 4 = true := by decide +kernel
private theorem five3764 : run (JointEval.check .five) 3764 4 = true := by decide +kernel
private theorem five3768 : run (JointEval.check .five) 3768 4 = true := by decide +kernel
private theorem five3772 : run (JointEval.check .five) 3772 4 = true := by decide +kernel
private theorem five3776 : run (JointEval.check .five) 3776 4 = true := by decide +kernel
private theorem five3780 : run (JointEval.check .five) 3780 4 = true := by decide +kernel
private theorem five3784 : run (JointEval.check .five) 3784 4 = true := by decide +kernel
private theorem five3788 : run (JointEval.check .five) 3788 4 = true := by decide +kernel
private theorem five3792 : run (JointEval.check .five) 3792 4 = true := by decide +kernel
private theorem five3796 : run (JointEval.check .five) 3796 4 = true := by decide +kernel
private theorem five3800 : run (JointEval.check .five) 3800 4 = true := by decide +kernel
private theorem five3804 : run (JointEval.check .five) 3804 4 = true := by decide +kernel
private theorem five3808 : run (JointEval.check .five) 3808 4 = true := by decide +kernel
private theorem five3812 : run (JointEval.check .five) 3812 4 = true := by decide +kernel
private theorem five3816 : run (JointEval.check .five) 3816 4 = true := by decide +kernel
private theorem five3820 : run (JointEval.check .five) 3820 4 = true := by decide +kernel
private theorem five3824 : run (JointEval.check .five) 3824 4 = true := by decide +kernel
private theorem five3828 : run (JointEval.check .five) 3828 4 = true := by decide +kernel
private theorem five3832 : run (JointEval.check .five) 3832 4 = true := by decide +kernel
private theorem five3836 : run (JointEval.check .five) 3836 4 = true := by decide +kernel
theorem five : Span (JointEval.check .five) 3712 3840 := (join (join (join (join (join (sound five3712) (sound five3716)) (join (sound five3720) (sound five3724))) (join (join (sound five3728) (sound five3732)) (join (sound five3736) (sound five3740)))) (join (join (join (sound five3744) (sound five3748)) (join (sound five3752) (sound five3756))) (join (join (sound five3760) (sound five3764)) (join (sound five3768) (sound five3772))))) (join (join (join (join (sound five3776) (sound five3780)) (join (sound five3784) (sound five3788))) (join (join (sound five3792) (sound five3796)) (join (sound five3800) (sound five3804)))) (join (join (join (sound five3808) (sound five3812)) (join (sound five3816) (sound five3820))) (join (join (sound five3824) (sound five3828)) (join (sound five3832) (sound five3836))))))
end TuranK4Minus.JointShapeChecks7.B29
