import TuranK4Minus.JointEval
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.JointShapeChecks7.B165
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five21120 : run (JointEval.check .five) 21120 4 = true := by decide +kernel
private theorem five21124 : run (JointEval.check .five) 21124 4 = true := by decide +kernel
private theorem five21128 : run (JointEval.check .five) 21128 4 = true := by decide +kernel
private theorem five21132 : run (JointEval.check .five) 21132 4 = true := by decide +kernel
private theorem five21136 : run (JointEval.check .five) 21136 4 = true := by decide +kernel
private theorem five21140 : run (JointEval.check .five) 21140 4 = true := by decide +kernel
private theorem five21144 : run (JointEval.check .five) 21144 4 = true := by decide +kernel
private theorem five21148 : run (JointEval.check .five) 21148 4 = true := by decide +kernel
private theorem five21152 : run (JointEval.check .five) 21152 4 = true := by decide +kernel
private theorem five21156 : run (JointEval.check .five) 21156 4 = true := by decide +kernel
private theorem five21160 : run (JointEval.check .five) 21160 4 = true := by decide +kernel
private theorem five21164 : run (JointEval.check .five) 21164 4 = true := by decide +kernel
private theorem five21168 : run (JointEval.check .five) 21168 4 = true := by decide +kernel
private theorem five21172 : run (JointEval.check .five) 21172 4 = true := by decide +kernel
private theorem five21176 : run (JointEval.check .five) 21176 4 = true := by decide +kernel
private theorem five21180 : run (JointEval.check .five) 21180 4 = true := by decide +kernel
private theorem five21184 : run (JointEval.check .five) 21184 4 = true := by decide +kernel
private theorem five21188 : run (JointEval.check .five) 21188 4 = true := by decide +kernel
private theorem five21192 : run (JointEval.check .five) 21192 4 = true := by decide +kernel
private theorem five21196 : run (JointEval.check .five) 21196 4 = true := by decide +kernel
private theorem five21200 : run (JointEval.check .five) 21200 4 = true := by decide +kernel
private theorem five21204 : run (JointEval.check .five) 21204 4 = true := by decide +kernel
private theorem five21208 : run (JointEval.check .five) 21208 4 = true := by decide +kernel
private theorem five21212 : run (JointEval.check .five) 21212 4 = true := by decide +kernel
private theorem five21216 : run (JointEval.check .five) 21216 4 = true := by decide +kernel
private theorem five21220 : run (JointEval.check .five) 21220 4 = true := by decide +kernel
private theorem five21224 : run (JointEval.check .five) 21224 4 = true := by decide +kernel
private theorem five21228 : run (JointEval.check .five) 21228 4 = true := by decide +kernel
private theorem five21232 : run (JointEval.check .five) 21232 4 = true := by decide +kernel
private theorem five21236 : run (JointEval.check .five) 21236 4 = true := by decide +kernel
private theorem five21240 : run (JointEval.check .five) 21240 4 = true := by decide +kernel
private theorem five21244 : run (JointEval.check .five) 21244 4 = true := by decide +kernel
theorem five : Span (JointEval.check .five) 21120 21248 := (join (join (join (join (join (sound five21120) (sound five21124)) (join (sound five21128) (sound five21132))) (join (join (sound five21136) (sound five21140)) (join (sound five21144) (sound five21148)))) (join (join (join (sound five21152) (sound five21156)) (join (sound five21160) (sound five21164))) (join (join (sound five21168) (sound five21172)) (join (sound five21176) (sound five21180))))) (join (join (join (join (sound five21184) (sound five21188)) (join (sound five21192) (sound five21196))) (join (join (sound five21200) (sound five21204)) (join (sound five21208) (sound five21212)))) (join (join (join (sound five21216) (sound five21220)) (join (sound five21224) (sound five21228))) (join (join (sound five21232) (sound five21236)) (join (sound five21240) (sound five21244))))))
end TuranK4Minus.JointShapeChecks7.B165
