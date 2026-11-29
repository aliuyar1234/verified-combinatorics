import TuranK4Minus.JointEval
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.JointShapeChecks7.B36
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five4608 : run (JointEval.check .five) 4608 4 = true := by decide +kernel
private theorem five4612 : run (JointEval.check .five) 4612 4 = true := by decide +kernel
private theorem five4616 : run (JointEval.check .five) 4616 4 = true := by decide +kernel
private theorem five4620 : run (JointEval.check .five) 4620 4 = true := by decide +kernel
private theorem five4624 : run (JointEval.check .five) 4624 4 = true := by decide +kernel
private theorem five4628 : run (JointEval.check .five) 4628 4 = true := by decide +kernel
private theorem five4632 : run (JointEval.check .five) 4632 4 = true := by decide +kernel
private theorem five4636 : run (JointEval.check .five) 4636 4 = true := by decide +kernel
private theorem five4640 : run (JointEval.check .five) 4640 4 = true := by decide +kernel
private theorem five4644 : run (JointEval.check .five) 4644 4 = true := by decide +kernel
private theorem five4648 : run (JointEval.check .five) 4648 4 = true := by decide +kernel
private theorem five4652 : run (JointEval.check .five) 4652 4 = true := by decide +kernel
private theorem five4656 : run (JointEval.check .five) 4656 4 = true := by decide +kernel
private theorem five4660 : run (JointEval.check .five) 4660 4 = true := by decide +kernel
private theorem five4664 : run (JointEval.check .five) 4664 4 = true := by decide +kernel
private theorem five4668 : run (JointEval.check .five) 4668 4 = true := by decide +kernel
private theorem five4672 : run (JointEval.check .five) 4672 4 = true := by decide +kernel
private theorem five4676 : run (JointEval.check .five) 4676 4 = true := by decide +kernel
private theorem five4680 : run (JointEval.check .five) 4680 4 = true := by decide +kernel
private theorem five4684 : run (JointEval.check .five) 4684 4 = true := by decide +kernel
private theorem five4688 : run (JointEval.check .five) 4688 4 = true := by decide +kernel
private theorem five4692 : run (JointEval.check .five) 4692 4 = true := by decide +kernel
private theorem five4696 : run (JointEval.check .five) 4696 4 = true := by decide +kernel
private theorem five4700 : run (JointEval.check .five) 4700 4 = true := by decide +kernel
private theorem five4704 : run (JointEval.check .five) 4704 4 = true := by decide +kernel
private theorem five4708 : run (JointEval.check .five) 4708 4 = true := by decide +kernel
private theorem five4712 : run (JointEval.check .five) 4712 4 = true := by decide +kernel
private theorem five4716 : run (JointEval.check .five) 4716 4 = true := by decide +kernel
private theorem five4720 : run (JointEval.check .five) 4720 4 = true := by decide +kernel
private theorem five4724 : run (JointEval.check .five) 4724 4 = true := by decide +kernel
private theorem five4728 : run (JointEval.check .five) 4728 4 = true := by decide +kernel
private theorem five4732 : run (JointEval.check .five) 4732 4 = true := by decide +kernel
theorem five : Span (JointEval.check .five) 4608 4736 := (join (join (join (join (join (sound five4608) (sound five4612)) (join (sound five4616) (sound five4620))) (join (join (sound five4624) (sound five4628)) (join (sound five4632) (sound five4636)))) (join (join (join (sound five4640) (sound five4644)) (join (sound five4648) (sound five4652))) (join (join (sound five4656) (sound five4660)) (join (sound five4664) (sound five4668))))) (join (join (join (join (sound five4672) (sound five4676)) (join (sound five4680) (sound five4684))) (join (join (sound five4688) (sound five4692)) (join (sound five4696) (sound five4700)))) (join (join (join (sound five4704) (sound five4708)) (join (sound five4712) (sound five4716))) (join (join (sound five4720) (sound five4724)) (join (sound five4728) (sound five4732))))))
end TuranK4Minus.JointShapeChecks7.B36
