import TuranK4Minus.JointEval
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.JointShapeChecks7.B23
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five2944 : run (JointEval.check .five) 2944 4 = true := by decide +kernel
private theorem five2948 : run (JointEval.check .five) 2948 4 = true := by decide +kernel
private theorem five2952 : run (JointEval.check .five) 2952 4 = true := by decide +kernel
private theorem five2956 : run (JointEval.check .five) 2956 4 = true := by decide +kernel
private theorem five2960 : run (JointEval.check .five) 2960 4 = true := by decide +kernel
private theorem five2964 : run (JointEval.check .five) 2964 4 = true := by decide +kernel
private theorem five2968 : run (JointEval.check .five) 2968 4 = true := by decide +kernel
private theorem five2972 : run (JointEval.check .five) 2972 4 = true := by decide +kernel
private theorem five2976 : run (JointEval.check .five) 2976 4 = true := by decide +kernel
private theorem five2980 : run (JointEval.check .five) 2980 4 = true := by decide +kernel
private theorem five2984 : run (JointEval.check .five) 2984 4 = true := by decide +kernel
private theorem five2988 : run (JointEval.check .five) 2988 4 = true := by decide +kernel
private theorem five2992 : run (JointEval.check .five) 2992 4 = true := by decide +kernel
private theorem five2996 : run (JointEval.check .five) 2996 4 = true := by decide +kernel
private theorem five3000 : run (JointEval.check .five) 3000 4 = true := by decide +kernel
private theorem five3004 : run (JointEval.check .five) 3004 4 = true := by decide +kernel
private theorem five3008 : run (JointEval.check .five) 3008 4 = true := by decide +kernel
private theorem five3012 : run (JointEval.check .five) 3012 4 = true := by decide +kernel
private theorem five3016 : run (JointEval.check .five) 3016 4 = true := by decide +kernel
private theorem five3020 : run (JointEval.check .five) 3020 4 = true := by decide +kernel
private theorem five3024 : run (JointEval.check .five) 3024 4 = true := by decide +kernel
private theorem five3028 : run (JointEval.check .five) 3028 4 = true := by decide +kernel
private theorem five3032 : run (JointEval.check .five) 3032 4 = true := by decide +kernel
private theorem five3036 : run (JointEval.check .five) 3036 4 = true := by decide +kernel
private theorem five3040 : run (JointEval.check .five) 3040 4 = true := by decide +kernel
private theorem five3044 : run (JointEval.check .five) 3044 4 = true := by decide +kernel
private theorem five3048 : run (JointEval.check .five) 3048 4 = true := by decide +kernel
private theorem five3052 : run (JointEval.check .five) 3052 4 = true := by decide +kernel
private theorem five3056 : run (JointEval.check .five) 3056 4 = true := by decide +kernel
private theorem five3060 : run (JointEval.check .five) 3060 4 = true := by decide +kernel
private theorem five3064 : run (JointEval.check .five) 3064 4 = true := by decide +kernel
private theorem five3068 : run (JointEval.check .five) 3068 4 = true := by decide +kernel
theorem five : Span (JointEval.check .five) 2944 3072 := (join (join (join (join (join (sound five2944) (sound five2948)) (join (sound five2952) (sound five2956))) (join (join (sound five2960) (sound five2964)) (join (sound five2968) (sound five2972)))) (join (join (join (sound five2976) (sound five2980)) (join (sound five2984) (sound five2988))) (join (join (sound five2992) (sound five2996)) (join (sound five3000) (sound five3004))))) (join (join (join (join (sound five3008) (sound five3012)) (join (sound five3016) (sound five3020))) (join (join (sound five3024) (sound five3028)) (join (sound five3032) (sound five3036)))) (join (join (join (sound five3040) (sound five3044)) (join (sound five3048) (sound five3052))) (join (join (sound five3056) (sound five3060)) (join (sound five3064) (sound five3068))))))
end TuranK4Minus.JointShapeChecks7.B23
