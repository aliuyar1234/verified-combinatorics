import TuranK4Minus.ShapeKernel
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B6
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem three576 : run (fastShapeOK .three) 576 4 = true := by decide +kernel
private theorem three580 : run (fastShapeOK .three) 580 4 = true := by decide +kernel
private theorem three584 : run (fastShapeOK .three) 584 4 = true := by decide +kernel
private theorem three588 : run (fastShapeOK .three) 588 4 = true := by decide +kernel
private theorem three592 : run (fastShapeOK .three) 592 4 = true := by decide +kernel
private theorem three596 : run (fastShapeOK .three) 596 4 = true := by decide +kernel
private theorem three600 : run (fastShapeOK .three) 600 4 = true := by decide +kernel
private theorem three604 : run (fastShapeOK .three) 604 4 = true := by decide +kernel
private theorem three608 : run (fastShapeOK .three) 608 4 = true := by decide +kernel
private theorem three612 : run (fastShapeOK .three) 612 4 = true := by decide +kernel
private theorem three616 : run (fastShapeOK .three) 616 4 = true := by decide +kernel
private theorem three620 : run (fastShapeOK .three) 620 4 = true := by decide +kernel
private theorem three624 : run (fastShapeOK .three) 624 4 = true := by decide +kernel
private theorem three628 : run (fastShapeOK .three) 628 4 = true := by decide +kernel
private theorem three632 : run (fastShapeOK .three) 632 4 = true := by decide +kernel
private theorem three636 : run (fastShapeOK .three) 636 4 = true := by decide +kernel
private theorem three640 : run (fastShapeOK .three) 640 4 = true := by decide +kernel
private theorem three644 : run (fastShapeOK .three) 644 4 = true := by decide +kernel
private theorem three648 : run (fastShapeOK .three) 648 4 = true := by decide +kernel
private theorem three652 : run (fastShapeOK .three) 652 4 = true := by decide +kernel
private theorem three656 : run (fastShapeOK .three) 656 4 = true := by decide +kernel
private theorem three660 : run (fastShapeOK .three) 660 4 = true := by decide +kernel
private theorem three664 : run (fastShapeOK .three) 664 4 = true := by decide +kernel
private theorem three668 : run (fastShapeOK .three) 668 4 = true := by decide +kernel
theorem three : Span (fastShapeOK .three) 576 672 := (join (join (join (join (sound three576) (join (sound three580) (sound three584))) (join (sound three588) (join (sound three592) (sound three596)))) (join (join (sound three600) (join (sound three604) (sound three608))) (join (sound three612) (join (sound three616) (sound three620))))) (join (join (join (sound three624) (join (sound three628) (sound three632))) (join (sound three636) (join (sound three640) (sound three644)))) (join (join (sound three648) (join (sound three652) (sound three656))) (join (sound three660) (join (sound three664) (sound three668))))))
private theorem five576 : run (fastShapeOK .five) 576 4 = true := by decide +kernel
private theorem five580 : run (fastShapeOK .five) 580 4 = true := by decide +kernel
private theorem five584 : run (fastShapeOK .five) 584 4 = true := by decide +kernel
private theorem five588 : run (fastShapeOK .five) 588 4 = true := by decide +kernel
private theorem five592 : run (fastShapeOK .five) 592 4 = true := by decide +kernel
private theorem five596 : run (fastShapeOK .five) 596 4 = true := by decide +kernel
private theorem five600 : run (fastShapeOK .five) 600 4 = true := by decide +kernel
private theorem five604 : run (fastShapeOK .five) 604 4 = true := by decide +kernel
private theorem five608 : run (fastShapeOK .five) 608 4 = true := by decide +kernel
private theorem five612 : run (fastShapeOK .five) 612 4 = true := by decide +kernel
private theorem five616 : run (fastShapeOK .five) 616 4 = true := by decide +kernel
private theorem five620 : run (fastShapeOK .five) 620 4 = true := by decide +kernel
private theorem five624 : run (fastShapeOK .five) 624 4 = true := by decide +kernel
private theorem five628 : run (fastShapeOK .five) 628 4 = true := by decide +kernel
private theorem five632 : run (fastShapeOK .five) 632 4 = true := by decide +kernel
private theorem five636 : run (fastShapeOK .five) 636 4 = true := by decide +kernel
private theorem five640 : run (fastShapeOK .five) 640 4 = true := by decide +kernel
private theorem five644 : run (fastShapeOK .five) 644 4 = true := by decide +kernel
private theorem five648 : run (fastShapeOK .five) 648 4 = true := by decide +kernel
private theorem five652 : run (fastShapeOK .five) 652 4 = true := by decide +kernel
private theorem five656 : run (fastShapeOK .five) 656 4 = true := by decide +kernel
private theorem five660 : run (fastShapeOK .five) 660 4 = true := by decide +kernel
private theorem five664 : run (fastShapeOK .five) 664 4 = true := by decide +kernel
private theorem five668 : run (fastShapeOK .five) 668 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 576 672 := (join (join (join (join (sound five576) (join (sound five580) (sound five584))) (join (sound five588) (join (sound five592) (sound five596)))) (join (join (sound five600) (join (sound five604) (sound five608))) (join (sound five612) (join (sound five616) (sound five620))))) (join (join (join (sound five624) (join (sound five628) (sound five632))) (join (sound five636) (join (sound five640) (sound five644)))) (join (join (sound five648) (join (sound five652) (sound five656))) (join (sound five660) (join (sound five664) (sound five668))))))
end TuranK4Minus.ShapeChecks7.B6
