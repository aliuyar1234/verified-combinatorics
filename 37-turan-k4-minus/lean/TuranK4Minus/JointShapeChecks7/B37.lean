import TuranK4Minus.JointEval
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.JointShapeChecks7.B37
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five4736 : run (JointEval.check .five) 4736 4 = true := by decide +kernel
private theorem five4740 : run (JointEval.check .five) 4740 4 = true := by decide +kernel
private theorem five4744 : run (JointEval.check .five) 4744 4 = true := by decide +kernel
private theorem five4748 : run (JointEval.check .five) 4748 4 = true := by decide +kernel
private theorem five4752 : run (JointEval.check .five) 4752 4 = true := by decide +kernel
private theorem five4756 : run (JointEval.check .five) 4756 4 = true := by decide +kernel
private theorem five4760 : run (JointEval.check .five) 4760 4 = true := by decide +kernel
private theorem five4764 : run (JointEval.check .five) 4764 4 = true := by decide +kernel
private theorem five4768 : run (JointEval.check .five) 4768 4 = true := by decide +kernel
private theorem five4772 : run (JointEval.check .five) 4772 4 = true := by decide +kernel
private theorem five4776 : run (JointEval.check .five) 4776 4 = true := by decide +kernel
private theorem five4780 : run (JointEval.check .five) 4780 4 = true := by decide +kernel
private theorem five4784 : run (JointEval.check .five) 4784 4 = true := by decide +kernel
private theorem five4788 : run (JointEval.check .five) 4788 4 = true := by decide +kernel
private theorem five4792 : run (JointEval.check .five) 4792 4 = true := by decide +kernel
private theorem five4796 : run (JointEval.check .five) 4796 4 = true := by decide +kernel
private theorem five4800 : run (JointEval.check .five) 4800 4 = true := by decide +kernel
private theorem five4804 : run (JointEval.check .five) 4804 4 = true := by decide +kernel
private theorem five4808 : run (JointEval.check .five) 4808 4 = true := by decide +kernel
private theorem five4812 : run (JointEval.check .five) 4812 4 = true := by decide +kernel
private theorem five4816 : run (JointEval.check .five) 4816 4 = true := by decide +kernel
private theorem five4820 : run (JointEval.check .five) 4820 4 = true := by decide +kernel
private theorem five4824 : run (JointEval.check .five) 4824 4 = true := by decide +kernel
private theorem five4828 : run (JointEval.check .five) 4828 4 = true := by decide +kernel
private theorem five4832 : run (JointEval.check .five) 4832 4 = true := by decide +kernel
private theorem five4836 : run (JointEval.check .five) 4836 4 = true := by decide +kernel
private theorem five4840 : run (JointEval.check .five) 4840 4 = true := by decide +kernel
private theorem five4844 : run (JointEval.check .five) 4844 4 = true := by decide +kernel
private theorem five4848 : run (JointEval.check .five) 4848 4 = true := by decide +kernel
private theorem five4852 : run (JointEval.check .five) 4852 4 = true := by decide +kernel
private theorem five4856 : run (JointEval.check .five) 4856 4 = true := by decide +kernel
private theorem five4860 : run (JointEval.check .five) 4860 4 = true := by decide +kernel
theorem five : Span (JointEval.check .five) 4736 4864 := (join (join (join (join (join (sound five4736) (sound five4740)) (join (sound five4744) (sound five4748))) (join (join (sound five4752) (sound five4756)) (join (sound five4760) (sound five4764)))) (join (join (join (sound five4768) (sound five4772)) (join (sound five4776) (sound five4780))) (join (join (sound five4784) (sound five4788)) (join (sound five4792) (sound five4796))))) (join (join (join (join (sound five4800) (sound five4804)) (join (sound five4808) (sound five4812))) (join (join (sound five4816) (sound five4820)) (join (sound five4824) (sound five4828)))) (join (join (join (sound five4832) (sound five4836)) (join (sound five4840) (sound five4844))) (join (join (sound five4848) (sound five4852)) (join (sound five4856) (sound five4860))))))
end TuranK4Minus.JointShapeChecks7.B37
