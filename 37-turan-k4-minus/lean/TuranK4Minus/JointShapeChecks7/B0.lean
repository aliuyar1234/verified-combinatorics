import TuranK4Minus.JointEval
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.JointShapeChecks7.B0
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem one0 : run (JointEval.check .one) 0 4 = true := by decide +kernel
private theorem one4 : run (JointEval.check .one) 4 4 = true := by decide +kernel
private theorem one8 : run (JointEval.check .one) 8 4 = true := by decide +kernel
private theorem one12 : run (JointEval.check .one) 12 3 = true := by decide +kernel
theorem one : Span (JointEval.check .one) 0 15 := (join (join (sound one0) (sound one4)) (join (sound one8) (sound one12)))
private theorem three0 : run (JointEval.check .three) 0 4 = true := by decide +kernel
private theorem three4 : run (JointEval.check .three) 4 4 = true := by decide +kernel
private theorem three8 : run (JointEval.check .three) 8 4 = true := by decide +kernel
private theorem three12 : run (JointEval.check .three) 12 4 = true := by decide +kernel
private theorem three16 : run (JointEval.check .three) 16 4 = true := by decide +kernel
private theorem three20 : run (JointEval.check .three) 20 4 = true := by decide +kernel
private theorem three24 : run (JointEval.check .three) 24 4 = true := by decide +kernel
private theorem three28 : run (JointEval.check .three) 28 4 = true := by decide +kernel
private theorem three32 : run (JointEval.check .three) 32 4 = true := by decide +kernel
private theorem three36 : run (JointEval.check .three) 36 4 = true := by decide +kernel
private theorem three40 : run (JointEval.check .three) 40 4 = true := by decide +kernel
private theorem three44 : run (JointEval.check .three) 44 4 = true := by decide +kernel
private theorem three48 : run (JointEval.check .three) 48 4 = true := by decide +kernel
private theorem three52 : run (JointEval.check .three) 52 4 = true := by decide +kernel
private theorem three56 : run (JointEval.check .three) 56 4 = true := by decide +kernel
private theorem three60 : run (JointEval.check .three) 60 4 = true := by decide +kernel
private theorem three64 : run (JointEval.check .three) 64 4 = true := by decide +kernel
private theorem three68 : run (JointEval.check .three) 68 4 = true := by decide +kernel
private theorem three72 : run (JointEval.check .three) 72 4 = true := by decide +kernel
private theorem three76 : run (JointEval.check .three) 76 4 = true := by decide +kernel
private theorem three80 : run (JointEval.check .three) 80 4 = true := by decide +kernel
private theorem three84 : run (JointEval.check .three) 84 4 = true := by decide +kernel
private theorem three88 : run (JointEval.check .three) 88 4 = true := by decide +kernel
private theorem three92 : run (JointEval.check .three) 92 4 = true := by decide +kernel
private theorem three96 : run (JointEval.check .three) 96 4 = true := by decide +kernel
private theorem three100 : run (JointEval.check .three) 100 4 = true := by decide +kernel
private theorem three104 : run (JointEval.check .three) 104 4 = true := by decide +kernel
private theorem three108 : run (JointEval.check .three) 108 4 = true := by decide +kernel
private theorem three112 : run (JointEval.check .three) 112 4 = true := by decide +kernel
private theorem three116 : run (JointEval.check .three) 116 4 = true := by decide +kernel
private theorem three120 : run (JointEval.check .three) 120 4 = true := by decide +kernel
private theorem three124 : run (JointEval.check .three) 124 4 = true := by decide +kernel
theorem three : Span (JointEval.check .three) 0 128 := (join (join (join (join (join (sound three0) (sound three4)) (join (sound three8) (sound three12))) (join (join (sound three16) (sound three20)) (join (sound three24) (sound three28)))) (join (join (join (sound three32) (sound three36)) (join (sound three40) (sound three44))) (join (join (sound three48) (sound three52)) (join (sound three56) (sound three60))))) (join (join (join (join (sound three64) (sound three68)) (join (sound three72) (sound three76))) (join (join (sound three80) (sound three84)) (join (sound three88) (sound three92)))) (join (join (join (sound three96) (sound three100)) (join (sound three104) (sound three108))) (join (join (sound three112) (sound three116)) (join (sound three120) (sound three124))))))
private theorem five0 : run (JointEval.check .five) 0 4 = true := by decide +kernel
private theorem five4 : run (JointEval.check .five) 4 4 = true := by decide +kernel
private theorem five8 : run (JointEval.check .five) 8 4 = true := by decide +kernel
private theorem five12 : run (JointEval.check .five) 12 4 = true := by decide +kernel
private theorem five16 : run (JointEval.check .five) 16 4 = true := by decide +kernel
private theorem five20 : run (JointEval.check .five) 20 4 = true := by decide +kernel
private theorem five24 : run (JointEval.check .five) 24 4 = true := by decide +kernel
private theorem five28 : run (JointEval.check .five) 28 4 = true := by decide +kernel
private theorem five32 : run (JointEval.check .five) 32 4 = true := by decide +kernel
private theorem five36 : run (JointEval.check .five) 36 4 = true := by decide +kernel
private theorem five40 : run (JointEval.check .five) 40 4 = true := by decide +kernel
private theorem five44 : run (JointEval.check .five) 44 4 = true := by decide +kernel
private theorem five48 : run (JointEval.check .five) 48 4 = true := by decide +kernel
private theorem five52 : run (JointEval.check .five) 52 4 = true := by decide +kernel
private theorem five56 : run (JointEval.check .five) 56 4 = true := by decide +kernel
private theorem five60 : run (JointEval.check .five) 60 4 = true := by decide +kernel
private theorem five64 : run (JointEval.check .five) 64 4 = true := by decide +kernel
private theorem five68 : run (JointEval.check .five) 68 4 = true := by decide +kernel
private theorem five72 : run (JointEval.check .five) 72 4 = true := by decide +kernel
private theorem five76 : run (JointEval.check .five) 76 4 = true := by decide +kernel
private theorem five80 : run (JointEval.check .five) 80 4 = true := by decide +kernel
private theorem five84 : run (JointEval.check .five) 84 4 = true := by decide +kernel
private theorem five88 : run (JointEval.check .five) 88 4 = true := by decide +kernel
private theorem five92 : run (JointEval.check .five) 92 4 = true := by decide +kernel
private theorem five96 : run (JointEval.check .five) 96 4 = true := by decide +kernel
private theorem five100 : run (JointEval.check .five) 100 4 = true := by decide +kernel
private theorem five104 : run (JointEval.check .five) 104 4 = true := by decide +kernel
private theorem five108 : run (JointEval.check .five) 108 4 = true := by decide +kernel
private theorem five112 : run (JointEval.check .five) 112 4 = true := by decide +kernel
private theorem five116 : run (JointEval.check .five) 116 4 = true := by decide +kernel
private theorem five120 : run (JointEval.check .five) 120 4 = true := by decide +kernel
private theorem five124 : run (JointEval.check .five) 124 4 = true := by decide +kernel
theorem five : Span (JointEval.check .five) 0 128 := (join (join (join (join (join (sound five0) (sound five4)) (join (sound five8) (sound five12))) (join (join (sound five16) (sound five20)) (join (sound five24) (sound five28)))) (join (join (join (sound five32) (sound five36)) (join (sound five40) (sound five44))) (join (join (sound five48) (sound five52)) (join (sound five56) (sound five60))))) (join (join (join (join (sound five64) (sound five68)) (join (sound five72) (sound five76))) (join (join (sound five80) (sound five84)) (join (sound five88) (sound five92)))) (join (join (join (sound five96) (sound five100)) (join (sound five104) (sound five108))) (join (join (sound five112) (sound five116)) (join (sound five120) (sound five124))))))
private theorem degree0 : run (JointEval.check .degree) 0 4 = true := by decide +kernel
private theorem degree4 : run (JointEval.check .degree) 4 4 = true := by decide +kernel
private theorem degree8 : run (JointEval.check .degree) 8 4 = true := by decide +kernel
private theorem degree12 : run (JointEval.check .degree) 12 4 = true := by decide +kernel
private theorem degree16 : run (JointEval.check .degree) 16 4 = true := by decide +kernel
private theorem degree20 : run (JointEval.check .degree) 20 4 = true := by decide +kernel
private theorem degree24 : run (JointEval.check .degree) 24 4 = true := by decide +kernel
private theorem degree28 : run (JointEval.check .degree) 28 4 = true := by decide +kernel
private theorem degree32 : run (JointEval.check .degree) 32 4 = true := by decide +kernel
private theorem degree36 : run (JointEval.check .degree) 36 4 = true := by decide +kernel
private theorem degree40 : run (JointEval.check .degree) 40 4 = true := by decide +kernel
private theorem degree44 : run (JointEval.check .degree) 44 4 = true := by decide +kernel
private theorem degree48 : run (JointEval.check .degree) 48 4 = true := by decide +kernel
private theorem degree52 : run (JointEval.check .degree) 52 4 = true := by decide +kernel
private theorem degree56 : run (JointEval.check .degree) 56 4 = true := by decide +kernel
private theorem degree60 : run (JointEval.check .degree) 60 4 = true := by decide +kernel
private theorem degree64 : run (JointEval.check .degree) 64 4 = true := by decide +kernel
private theorem degree68 : run (JointEval.check .degree) 68 4 = true := by decide +kernel
private theorem degree72 : run (JointEval.check .degree) 72 4 = true := by decide +kernel
private theorem degree76 : run (JointEval.check .degree) 76 4 = true := by decide +kernel
private theorem degree80 : run (JointEval.check .degree) 80 4 = true := by decide +kernel
private theorem degree84 : run (JointEval.check .degree) 84 4 = true := by decide +kernel
private theorem degree88 : run (JointEval.check .degree) 88 4 = true := by decide +kernel
private theorem degree92 : run (JointEval.check .degree) 92 4 = true := by decide +kernel
private theorem degree96 : run (JointEval.check .degree) 96 4 = true := by decide +kernel
private theorem degree100 : run (JointEval.check .degree) 100 4 = true := by decide +kernel
private theorem degree104 : run (JointEval.check .degree) 104 4 = true := by decide +kernel
private theorem degree108 : run (JointEval.check .degree) 108 4 = true := by decide +kernel
private theorem degree112 : run (JointEval.check .degree) 112 4 = true := by decide +kernel
private theorem degree116 : run (JointEval.check .degree) 116 4 = true := by decide +kernel
private theorem degree120 : run (JointEval.check .degree) 120 4 = true := by decide +kernel
private theorem degree124 : run (JointEval.check .degree) 124 4 = true := by decide +kernel
theorem degree : Span (JointEval.check .degree) 0 128 := (join (join (join (join (join (sound degree0) (sound degree4)) (join (sound degree8) (sound degree12))) (join (join (sound degree16) (sound degree20)) (join (sound degree24) (sound degree28)))) (join (join (join (sound degree32) (sound degree36)) (join (sound degree40) (sound degree44))) (join (join (sound degree48) (sound degree52)) (join (sound degree56) (sound degree60))))) (join (join (join (join (sound degree64) (sound degree68)) (join (sound degree72) (sound degree76))) (join (join (sound degree80) (sound degree84)) (join (sound degree88) (sound degree92)))) (join (join (join (sound degree96) (sound degree100)) (join (sound degree104) (sound degree108))) (join (join (sound degree112) (sound degree116)) (join (sound degree120) (sound degree124))))))
end TuranK4Minus.JointShapeChecks7.B0
