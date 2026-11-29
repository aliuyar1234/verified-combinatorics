import TuranK4Minus.JointEval
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.JointShapeChecks7.B21
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five2688 : run (JointEval.check .five) 2688 4 = true := by decide +kernel
private theorem five2692 : run (JointEval.check .five) 2692 4 = true := by decide +kernel
private theorem five2696 : run (JointEval.check .five) 2696 4 = true := by decide +kernel
private theorem five2700 : run (JointEval.check .five) 2700 4 = true := by decide +kernel
private theorem five2704 : run (JointEval.check .five) 2704 4 = true := by decide +kernel
private theorem five2708 : run (JointEval.check .five) 2708 4 = true := by decide +kernel
private theorem five2712 : run (JointEval.check .five) 2712 4 = true := by decide +kernel
private theorem five2716 : run (JointEval.check .five) 2716 4 = true := by decide +kernel
private theorem five2720 : run (JointEval.check .five) 2720 4 = true := by decide +kernel
private theorem five2724 : run (JointEval.check .five) 2724 4 = true := by decide +kernel
private theorem five2728 : run (JointEval.check .five) 2728 4 = true := by decide +kernel
private theorem five2732 : run (JointEval.check .five) 2732 4 = true := by decide +kernel
private theorem five2736 : run (JointEval.check .five) 2736 4 = true := by decide +kernel
private theorem five2740 : run (JointEval.check .five) 2740 4 = true := by decide +kernel
private theorem five2744 : run (JointEval.check .five) 2744 4 = true := by decide +kernel
private theorem five2748 : run (JointEval.check .five) 2748 4 = true := by decide +kernel
private theorem five2752 : run (JointEval.check .five) 2752 4 = true := by decide +kernel
private theorem five2756 : run (JointEval.check .five) 2756 4 = true := by decide +kernel
private theorem five2760 : run (JointEval.check .five) 2760 4 = true := by decide +kernel
private theorem five2764 : run (JointEval.check .five) 2764 4 = true := by decide +kernel
private theorem five2768 : run (JointEval.check .five) 2768 4 = true := by decide +kernel
private theorem five2772 : run (JointEval.check .five) 2772 4 = true := by decide +kernel
private theorem five2776 : run (JointEval.check .five) 2776 4 = true := by decide +kernel
private theorem five2780 : run (JointEval.check .five) 2780 4 = true := by decide +kernel
private theorem five2784 : run (JointEval.check .five) 2784 4 = true := by decide +kernel
private theorem five2788 : run (JointEval.check .five) 2788 4 = true := by decide +kernel
private theorem five2792 : run (JointEval.check .five) 2792 4 = true := by decide +kernel
private theorem five2796 : run (JointEval.check .five) 2796 4 = true := by decide +kernel
private theorem five2800 : run (JointEval.check .five) 2800 4 = true := by decide +kernel
private theorem five2804 : run (JointEval.check .five) 2804 4 = true := by decide +kernel
private theorem five2808 : run (JointEval.check .five) 2808 4 = true := by decide +kernel
private theorem five2812 : run (JointEval.check .five) 2812 4 = true := by decide +kernel
theorem five : Span (JointEval.check .five) 2688 2816 := (join (join (join (join (join (sound five2688) (sound five2692)) (join (sound five2696) (sound five2700))) (join (join (sound five2704) (sound five2708)) (join (sound five2712) (sound five2716)))) (join (join (join (sound five2720) (sound five2724)) (join (sound five2728) (sound five2732))) (join (join (sound five2736) (sound five2740)) (join (sound five2744) (sound five2748))))) (join (join (join (join (sound five2752) (sound five2756)) (join (sound five2760) (sound five2764))) (join (join (sound five2768) (sound five2772)) (join (sound five2776) (sound five2780)))) (join (join (join (sound five2784) (sound five2788)) (join (sound five2792) (sound five2796))) (join (join (sound five2800) (sound five2804)) (join (sound five2808) (sound five2812))))))
end TuranK4Minus.JointShapeChecks7.B21
