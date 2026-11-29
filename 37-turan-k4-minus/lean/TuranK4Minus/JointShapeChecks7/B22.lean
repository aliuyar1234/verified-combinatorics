import TuranK4Minus.JointEval
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.JointShapeChecks7.B22
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five2816 : run (JointEval.check .five) 2816 4 = true := by decide +kernel
private theorem five2820 : run (JointEval.check .five) 2820 4 = true := by decide +kernel
private theorem five2824 : run (JointEval.check .five) 2824 4 = true := by decide +kernel
private theorem five2828 : run (JointEval.check .five) 2828 4 = true := by decide +kernel
private theorem five2832 : run (JointEval.check .five) 2832 4 = true := by decide +kernel
private theorem five2836 : run (JointEval.check .five) 2836 4 = true := by decide +kernel
private theorem five2840 : run (JointEval.check .five) 2840 4 = true := by decide +kernel
private theorem five2844 : run (JointEval.check .five) 2844 4 = true := by decide +kernel
private theorem five2848 : run (JointEval.check .five) 2848 4 = true := by decide +kernel
private theorem five2852 : run (JointEval.check .five) 2852 4 = true := by decide +kernel
private theorem five2856 : run (JointEval.check .five) 2856 4 = true := by decide +kernel
private theorem five2860 : run (JointEval.check .five) 2860 4 = true := by decide +kernel
private theorem five2864 : run (JointEval.check .five) 2864 4 = true := by decide +kernel
private theorem five2868 : run (JointEval.check .five) 2868 4 = true := by decide +kernel
private theorem five2872 : run (JointEval.check .five) 2872 4 = true := by decide +kernel
private theorem five2876 : run (JointEval.check .five) 2876 4 = true := by decide +kernel
private theorem five2880 : run (JointEval.check .five) 2880 4 = true := by decide +kernel
private theorem five2884 : run (JointEval.check .five) 2884 4 = true := by decide +kernel
private theorem five2888 : run (JointEval.check .five) 2888 4 = true := by decide +kernel
private theorem five2892 : run (JointEval.check .five) 2892 4 = true := by decide +kernel
private theorem five2896 : run (JointEval.check .five) 2896 4 = true := by decide +kernel
private theorem five2900 : run (JointEval.check .five) 2900 4 = true := by decide +kernel
private theorem five2904 : run (JointEval.check .five) 2904 4 = true := by decide +kernel
private theorem five2908 : run (JointEval.check .five) 2908 4 = true := by decide +kernel
private theorem five2912 : run (JointEval.check .five) 2912 4 = true := by decide +kernel
private theorem five2916 : run (JointEval.check .five) 2916 4 = true := by decide +kernel
private theorem five2920 : run (JointEval.check .five) 2920 4 = true := by decide +kernel
private theorem five2924 : run (JointEval.check .five) 2924 4 = true := by decide +kernel
private theorem five2928 : run (JointEval.check .five) 2928 4 = true := by decide +kernel
private theorem five2932 : run (JointEval.check .five) 2932 4 = true := by decide +kernel
private theorem five2936 : run (JointEval.check .five) 2936 4 = true := by decide +kernel
private theorem five2940 : run (JointEval.check .five) 2940 4 = true := by decide +kernel
theorem five : Span (JointEval.check .five) 2816 2944 := (join (join (join (join (join (sound five2816) (sound five2820)) (join (sound five2824) (sound five2828))) (join (join (sound five2832) (sound five2836)) (join (sound five2840) (sound five2844)))) (join (join (join (sound five2848) (sound five2852)) (join (sound five2856) (sound five2860))) (join (join (sound five2864) (sound five2868)) (join (sound five2872) (sound five2876))))) (join (join (join (join (sound five2880) (sound five2884)) (join (sound five2888) (sound five2892))) (join (join (sound five2896) (sound five2900)) (join (sound five2904) (sound five2908)))) (join (join (join (sound five2912) (sound five2916)) (join (sound five2920) (sound five2924))) (join (join (sound five2928) (sound five2932)) (join (sound five2936) (sound five2940))))))
end TuranK4Minus.JointShapeChecks7.B22
