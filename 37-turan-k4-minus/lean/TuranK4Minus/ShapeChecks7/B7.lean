import TuranK4Minus.ShapeKernel
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B7
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem three672 : run (fastShapeOK .three) 672 4 = true := by decide +kernel
private theorem three676 : run (fastShapeOK .three) 676 4 = true := by decide +kernel
private theorem three680 : run (fastShapeOK .three) 680 4 = true := by decide +kernel
private theorem three684 : run (fastShapeOK .three) 684 4 = true := by decide +kernel
private theorem three688 : run (fastShapeOK .three) 688 4 = true := by decide +kernel
private theorem three692 : run (fastShapeOK .three) 692 4 = true := by decide +kernel
private theorem three696 : run (fastShapeOK .three) 696 4 = true := by decide +kernel
private theorem three700 : run (fastShapeOK .three) 700 4 = true := by decide +kernel
private theorem three704 : run (fastShapeOK .three) 704 4 = true := by decide +kernel
private theorem three708 : run (fastShapeOK .three) 708 4 = true := by decide +kernel
private theorem three712 : run (fastShapeOK .three) 712 4 = true := by decide +kernel
private theorem three716 : run (fastShapeOK .three) 716 4 = true := by decide +kernel
private theorem three720 : run (fastShapeOK .three) 720 4 = true := by decide +kernel
private theorem three724 : run (fastShapeOK .three) 724 4 = true := by decide +kernel
private theorem three728 : run (fastShapeOK .three) 728 4 = true := by decide +kernel
private theorem three732 : run (fastShapeOK .three) 732 4 = true := by decide +kernel
private theorem three736 : run (fastShapeOK .three) 736 4 = true := by decide +kernel
private theorem three740 : run (fastShapeOK .three) 740 4 = true := by decide +kernel
private theorem three744 : run (fastShapeOK .three) 744 4 = true := by decide +kernel
private theorem three748 : run (fastShapeOK .three) 748 4 = true := by decide +kernel
private theorem three752 : run (fastShapeOK .three) 752 4 = true := by decide +kernel
private theorem three756 : run (fastShapeOK .three) 756 4 = true := by decide +kernel
private theorem three760 : run (fastShapeOK .three) 760 4 = true := by decide +kernel
private theorem three764 : run (fastShapeOK .three) 764 4 = true := by decide +kernel
theorem three : Span (fastShapeOK .three) 672 768 := (join (join (join (join (sound three672) (join (sound three676) (sound three680))) (join (sound three684) (join (sound three688) (sound three692)))) (join (join (sound three696) (join (sound three700) (sound three704))) (join (sound three708) (join (sound three712) (sound three716))))) (join (join (join (sound three720) (join (sound three724) (sound three728))) (join (sound three732) (join (sound three736) (sound three740)))) (join (join (sound three744) (join (sound three748) (sound three752))) (join (sound three756) (join (sound three760) (sound three764))))))
private theorem five672 : run (fastShapeOK .five) 672 4 = true := by decide +kernel
private theorem five676 : run (fastShapeOK .five) 676 4 = true := by decide +kernel
private theorem five680 : run (fastShapeOK .five) 680 4 = true := by decide +kernel
private theorem five684 : run (fastShapeOK .five) 684 4 = true := by decide +kernel
private theorem five688 : run (fastShapeOK .five) 688 4 = true := by decide +kernel
private theorem five692 : run (fastShapeOK .five) 692 4 = true := by decide +kernel
private theorem five696 : run (fastShapeOK .five) 696 4 = true := by decide +kernel
private theorem five700 : run (fastShapeOK .five) 700 4 = true := by decide +kernel
private theorem five704 : run (fastShapeOK .five) 704 4 = true := by decide +kernel
private theorem five708 : run (fastShapeOK .five) 708 4 = true := by decide +kernel
private theorem five712 : run (fastShapeOK .five) 712 4 = true := by decide +kernel
private theorem five716 : run (fastShapeOK .five) 716 4 = true := by decide +kernel
private theorem five720 : run (fastShapeOK .five) 720 4 = true := by decide +kernel
private theorem five724 : run (fastShapeOK .five) 724 4 = true := by decide +kernel
private theorem five728 : run (fastShapeOK .five) 728 4 = true := by decide +kernel
private theorem five732 : run (fastShapeOK .five) 732 4 = true := by decide +kernel
private theorem five736 : run (fastShapeOK .five) 736 4 = true := by decide +kernel
private theorem five740 : run (fastShapeOK .five) 740 4 = true := by decide +kernel
private theorem five744 : run (fastShapeOK .five) 744 4 = true := by decide +kernel
private theorem five748 : run (fastShapeOK .five) 748 4 = true := by decide +kernel
private theorem five752 : run (fastShapeOK .five) 752 4 = true := by decide +kernel
private theorem five756 : run (fastShapeOK .five) 756 4 = true := by decide +kernel
private theorem five760 : run (fastShapeOK .five) 760 4 = true := by decide +kernel
private theorem five764 : run (fastShapeOK .five) 764 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 672 768 := (join (join (join (join (sound five672) (join (sound five676) (sound five680))) (join (sound five684) (join (sound five688) (sound five692)))) (join (join (sound five696) (join (sound five700) (sound five704))) (join (sound five708) (join (sound five712) (sound five716))))) (join (join (join (sound five720) (join (sound five724) (sound five728))) (join (sound five732) (join (sound five736) (sound five740)))) (join (join (sound five744) (join (sound five748) (sound five752))) (join (sound five756) (join (sound five760) (sound five764))))))
end TuranK4Minus.ShapeChecks7.B7
