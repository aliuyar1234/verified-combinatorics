import TuranK4Minus.JointEval
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.JointShapeChecks7.B75
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five9600 : run (JointEval.check .five) 9600 4 = true := by decide +kernel
private theorem five9604 : run (JointEval.check .five) 9604 4 = true := by decide +kernel
private theorem five9608 : run (JointEval.check .five) 9608 4 = true := by decide +kernel
private theorem five9612 : run (JointEval.check .five) 9612 4 = true := by decide +kernel
private theorem five9616 : run (JointEval.check .five) 9616 4 = true := by decide +kernel
private theorem five9620 : run (JointEval.check .five) 9620 4 = true := by decide +kernel
private theorem five9624 : run (JointEval.check .five) 9624 4 = true := by decide +kernel
private theorem five9628 : run (JointEval.check .five) 9628 4 = true := by decide +kernel
private theorem five9632 : run (JointEval.check .five) 9632 4 = true := by decide +kernel
private theorem five9636 : run (JointEval.check .five) 9636 4 = true := by decide +kernel
private theorem five9640 : run (JointEval.check .five) 9640 4 = true := by decide +kernel
private theorem five9644 : run (JointEval.check .five) 9644 4 = true := by decide +kernel
private theorem five9648 : run (JointEval.check .five) 9648 4 = true := by decide +kernel
private theorem five9652 : run (JointEval.check .five) 9652 4 = true := by decide +kernel
private theorem five9656 : run (JointEval.check .five) 9656 4 = true := by decide +kernel
private theorem five9660 : run (JointEval.check .five) 9660 4 = true := by decide +kernel
private theorem five9664 : run (JointEval.check .five) 9664 4 = true := by decide +kernel
private theorem five9668 : run (JointEval.check .five) 9668 4 = true := by decide +kernel
private theorem five9672 : run (JointEval.check .five) 9672 4 = true := by decide +kernel
private theorem five9676 : run (JointEval.check .five) 9676 4 = true := by decide +kernel
private theorem five9680 : run (JointEval.check .five) 9680 4 = true := by decide +kernel
private theorem five9684 : run (JointEval.check .five) 9684 4 = true := by decide +kernel
private theorem five9688 : run (JointEval.check .five) 9688 4 = true := by decide +kernel
private theorem five9692 : run (JointEval.check .five) 9692 4 = true := by decide +kernel
private theorem five9696 : run (JointEval.check .five) 9696 4 = true := by decide +kernel
private theorem five9700 : run (JointEval.check .five) 9700 4 = true := by decide +kernel
private theorem five9704 : run (JointEval.check .five) 9704 4 = true := by decide +kernel
private theorem five9708 : run (JointEval.check .five) 9708 4 = true := by decide +kernel
private theorem five9712 : run (JointEval.check .five) 9712 4 = true := by decide +kernel
private theorem five9716 : run (JointEval.check .five) 9716 4 = true := by decide +kernel
private theorem five9720 : run (JointEval.check .five) 9720 4 = true := by decide +kernel
private theorem five9724 : run (JointEval.check .five) 9724 4 = true := by decide +kernel
theorem five : Span (JointEval.check .five) 9600 9728 := (join (join (join (join (join (sound five9600) (sound five9604)) (join (sound five9608) (sound five9612))) (join (join (sound five9616) (sound five9620)) (join (sound five9624) (sound five9628)))) (join (join (join (sound five9632) (sound five9636)) (join (sound five9640) (sound five9644))) (join (join (sound five9648) (sound five9652)) (join (sound five9656) (sound five9660))))) (join (join (join (join (sound five9664) (sound five9668)) (join (sound five9672) (sound five9676))) (join (join (sound five9680) (sound five9684)) (join (sound five9688) (sound five9692)))) (join (join (join (sound five9696) (sound five9700)) (join (sound five9704) (sound five9708))) (join (join (sound five9712) (sound five9716)) (join (sound five9720) (sound five9724))))))
end TuranK4Minus.JointShapeChecks7.B75
