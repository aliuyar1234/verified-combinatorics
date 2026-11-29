import TuranK4Minus.JointEval
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.JointShapeChecks7.B99
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five12672 : run (JointEval.check .five) 12672 4 = true := by decide +kernel
private theorem five12676 : run (JointEval.check .five) 12676 4 = true := by decide +kernel
private theorem five12680 : run (JointEval.check .five) 12680 4 = true := by decide +kernel
private theorem five12684 : run (JointEval.check .five) 12684 4 = true := by decide +kernel
private theorem five12688 : run (JointEval.check .five) 12688 4 = true := by decide +kernel
private theorem five12692 : run (JointEval.check .five) 12692 4 = true := by decide +kernel
private theorem five12696 : run (JointEval.check .five) 12696 4 = true := by decide +kernel
private theorem five12700 : run (JointEval.check .five) 12700 4 = true := by decide +kernel
private theorem five12704 : run (JointEval.check .five) 12704 4 = true := by decide +kernel
private theorem five12708 : run (JointEval.check .five) 12708 4 = true := by decide +kernel
private theorem five12712 : run (JointEval.check .five) 12712 4 = true := by decide +kernel
private theorem five12716 : run (JointEval.check .five) 12716 4 = true := by decide +kernel
private theorem five12720 : run (JointEval.check .five) 12720 4 = true := by decide +kernel
private theorem five12724 : run (JointEval.check .five) 12724 4 = true := by decide +kernel
private theorem five12728 : run (JointEval.check .five) 12728 4 = true := by decide +kernel
private theorem five12732 : run (JointEval.check .five) 12732 4 = true := by decide +kernel
private theorem five12736 : run (JointEval.check .five) 12736 4 = true := by decide +kernel
private theorem five12740 : run (JointEval.check .five) 12740 4 = true := by decide +kernel
private theorem five12744 : run (JointEval.check .five) 12744 4 = true := by decide +kernel
private theorem five12748 : run (JointEval.check .five) 12748 4 = true := by decide +kernel
private theorem five12752 : run (JointEval.check .five) 12752 4 = true := by decide +kernel
private theorem five12756 : run (JointEval.check .five) 12756 4 = true := by decide +kernel
private theorem five12760 : run (JointEval.check .five) 12760 4 = true := by decide +kernel
private theorem five12764 : run (JointEval.check .five) 12764 4 = true := by decide +kernel
private theorem five12768 : run (JointEval.check .five) 12768 4 = true := by decide +kernel
private theorem five12772 : run (JointEval.check .five) 12772 4 = true := by decide +kernel
private theorem five12776 : run (JointEval.check .five) 12776 4 = true := by decide +kernel
private theorem five12780 : run (JointEval.check .five) 12780 4 = true := by decide +kernel
private theorem five12784 : run (JointEval.check .five) 12784 4 = true := by decide +kernel
private theorem five12788 : run (JointEval.check .five) 12788 4 = true := by decide +kernel
private theorem five12792 : run (JointEval.check .five) 12792 4 = true := by decide +kernel
private theorem five12796 : run (JointEval.check .five) 12796 4 = true := by decide +kernel
theorem five : Span (JointEval.check .five) 12672 12800 := (join (join (join (join (join (sound five12672) (sound five12676)) (join (sound five12680) (sound five12684))) (join (join (sound five12688) (sound five12692)) (join (sound five12696) (sound five12700)))) (join (join (join (sound five12704) (sound five12708)) (join (sound five12712) (sound five12716))) (join (join (sound five12720) (sound five12724)) (join (sound five12728) (sound five12732))))) (join (join (join (join (sound five12736) (sound five12740)) (join (sound five12744) (sound five12748))) (join (join (sound five12752) (sound five12756)) (join (sound five12760) (sound five12764)))) (join (join (join (sound five12768) (sound five12772)) (join (sound five12776) (sound five12780))) (join (join (sound five12784) (sound five12788)) (join (sound five12792) (sound five12796))))))
end TuranK4Minus.JointShapeChecks7.B99
