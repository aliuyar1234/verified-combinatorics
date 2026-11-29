import TuranK4Minus.ShapeKernel
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B0
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem one0 : run (fastShapeOK .one) 0 4 = true := by decide +kernel
private theorem one4 : run (fastShapeOK .one) 4 4 = true := by decide +kernel
private theorem one8 : run (fastShapeOK .one) 8 4 = true := by decide +kernel
private theorem one12 : run (fastShapeOK .one) 12 3 = true := by decide +kernel
theorem one : Span (fastShapeOK .one) 0 15 := (join (join (sound one0) (sound one4)) (join (sound one8) (sound one12)))
private theorem three0 : run (fastShapeOK .three) 0 4 = true := by decide +kernel
private theorem three4 : run (fastShapeOK .three) 4 4 = true := by decide +kernel
private theorem three8 : run (fastShapeOK .three) 8 4 = true := by decide +kernel
private theorem three12 : run (fastShapeOK .three) 12 4 = true := by decide +kernel
private theorem three16 : run (fastShapeOK .three) 16 4 = true := by decide +kernel
private theorem three20 : run (fastShapeOK .three) 20 4 = true := by decide +kernel
private theorem three24 : run (fastShapeOK .three) 24 4 = true := by decide +kernel
private theorem three28 : run (fastShapeOK .three) 28 4 = true := by decide +kernel
private theorem three32 : run (fastShapeOK .three) 32 4 = true := by decide +kernel
private theorem three36 : run (fastShapeOK .three) 36 4 = true := by decide +kernel
private theorem three40 : run (fastShapeOK .three) 40 4 = true := by decide +kernel
private theorem three44 : run (fastShapeOK .three) 44 4 = true := by decide +kernel
private theorem three48 : run (fastShapeOK .three) 48 4 = true := by decide +kernel
private theorem three52 : run (fastShapeOK .three) 52 4 = true := by decide +kernel
private theorem three56 : run (fastShapeOK .three) 56 4 = true := by decide +kernel
private theorem three60 : run (fastShapeOK .three) 60 4 = true := by decide +kernel
private theorem three64 : run (fastShapeOK .three) 64 4 = true := by decide +kernel
private theorem three68 : run (fastShapeOK .three) 68 4 = true := by decide +kernel
private theorem three72 : run (fastShapeOK .three) 72 4 = true := by decide +kernel
private theorem three76 : run (fastShapeOK .three) 76 4 = true := by decide +kernel
private theorem three80 : run (fastShapeOK .three) 80 4 = true := by decide +kernel
private theorem three84 : run (fastShapeOK .three) 84 4 = true := by decide +kernel
private theorem three88 : run (fastShapeOK .three) 88 4 = true := by decide +kernel
private theorem three92 : run (fastShapeOK .three) 92 4 = true := by decide +kernel
theorem three : Span (fastShapeOK .three) 0 96 := (join (join (join (join (sound three0) (join (sound three4) (sound three8))) (join (sound three12) (join (sound three16) (sound three20)))) (join (join (sound three24) (join (sound three28) (sound three32))) (join (sound three36) (join (sound three40) (sound three44))))) (join (join (join (sound three48) (join (sound three52) (sound three56))) (join (sound three60) (join (sound three64) (sound three68)))) (join (join (sound three72) (join (sound three76) (sound three80))) (join (sound three84) (join (sound three88) (sound three92))))))
private theorem five0 : run (fastShapeOK .five) 0 4 = true := by decide +kernel
private theorem five4 : run (fastShapeOK .five) 4 4 = true := by decide +kernel
private theorem five8 : run (fastShapeOK .five) 8 4 = true := by decide +kernel
private theorem five12 : run (fastShapeOK .five) 12 4 = true := by decide +kernel
private theorem five16 : run (fastShapeOK .five) 16 4 = true := by decide +kernel
private theorem five20 : run (fastShapeOK .five) 20 4 = true := by decide +kernel
private theorem five24 : run (fastShapeOK .five) 24 4 = true := by decide +kernel
private theorem five28 : run (fastShapeOK .five) 28 4 = true := by decide +kernel
private theorem five32 : run (fastShapeOK .five) 32 4 = true := by decide +kernel
private theorem five36 : run (fastShapeOK .five) 36 4 = true := by decide +kernel
private theorem five40 : run (fastShapeOK .five) 40 4 = true := by decide +kernel
private theorem five44 : run (fastShapeOK .five) 44 4 = true := by decide +kernel
private theorem five48 : run (fastShapeOK .five) 48 4 = true := by decide +kernel
private theorem five52 : run (fastShapeOK .five) 52 4 = true := by decide +kernel
private theorem five56 : run (fastShapeOK .five) 56 4 = true := by decide +kernel
private theorem five60 : run (fastShapeOK .five) 60 4 = true := by decide +kernel
private theorem five64 : run (fastShapeOK .five) 64 4 = true := by decide +kernel
private theorem five68 : run (fastShapeOK .five) 68 4 = true := by decide +kernel
private theorem five72 : run (fastShapeOK .five) 72 4 = true := by decide +kernel
private theorem five76 : run (fastShapeOK .five) 76 4 = true := by decide +kernel
private theorem five80 : run (fastShapeOK .five) 80 4 = true := by decide +kernel
private theorem five84 : run (fastShapeOK .five) 84 4 = true := by decide +kernel
private theorem five88 : run (fastShapeOK .five) 88 4 = true := by decide +kernel
private theorem five92 : run (fastShapeOK .five) 92 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 0 96 := (join (join (join (join (sound five0) (join (sound five4) (sound five8))) (join (sound five12) (join (sound five16) (sound five20)))) (join (join (sound five24) (join (sound five28) (sound five32))) (join (sound five36) (join (sound five40) (sound five44))))) (join (join (join (sound five48) (join (sound five52) (sound five56))) (join (sound five60) (join (sound five64) (sound five68)))) (join (join (sound five72) (join (sound five76) (sound five80))) (join (sound five84) (join (sound five88) (sound five92))))))
private theorem degree0 : run (fastShapeOK .degree) 0 4 = true := by decide +kernel
private theorem degree4 : run (fastShapeOK .degree) 4 4 = true := by decide +kernel
private theorem degree8 : run (fastShapeOK .degree) 8 4 = true := by decide +kernel
private theorem degree12 : run (fastShapeOK .degree) 12 4 = true := by decide +kernel
private theorem degree16 : run (fastShapeOK .degree) 16 4 = true := by decide +kernel
private theorem degree20 : run (fastShapeOK .degree) 20 4 = true := by decide +kernel
private theorem degree24 : run (fastShapeOK .degree) 24 4 = true := by decide +kernel
private theorem degree28 : run (fastShapeOK .degree) 28 4 = true := by decide +kernel
private theorem degree32 : run (fastShapeOK .degree) 32 4 = true := by decide +kernel
private theorem degree36 : run (fastShapeOK .degree) 36 4 = true := by decide +kernel
private theorem degree40 : run (fastShapeOK .degree) 40 4 = true := by decide +kernel
private theorem degree44 : run (fastShapeOK .degree) 44 4 = true := by decide +kernel
private theorem degree48 : run (fastShapeOK .degree) 48 4 = true := by decide +kernel
private theorem degree52 : run (fastShapeOK .degree) 52 4 = true := by decide +kernel
private theorem degree56 : run (fastShapeOK .degree) 56 4 = true := by decide +kernel
private theorem degree60 : run (fastShapeOK .degree) 60 4 = true := by decide +kernel
private theorem degree64 : run (fastShapeOK .degree) 64 4 = true := by decide +kernel
private theorem degree68 : run (fastShapeOK .degree) 68 4 = true := by decide +kernel
private theorem degree72 : run (fastShapeOK .degree) 72 4 = true := by decide +kernel
private theorem degree76 : run (fastShapeOK .degree) 76 4 = true := by decide +kernel
private theorem degree80 : run (fastShapeOK .degree) 80 4 = true := by decide +kernel
private theorem degree84 : run (fastShapeOK .degree) 84 4 = true := by decide +kernel
private theorem degree88 : run (fastShapeOK .degree) 88 4 = true := by decide +kernel
private theorem degree92 : run (fastShapeOK .degree) 92 4 = true := by decide +kernel
theorem degree : Span (fastShapeOK .degree) 0 96 := (join (join (join (join (sound degree0) (join (sound degree4) (sound degree8))) (join (sound degree12) (join (sound degree16) (sound degree20)))) (join (join (sound degree24) (join (sound degree28) (sound degree32))) (join (sound degree36) (join (sound degree40) (sound degree44))))) (join (join (join (sound degree48) (join (sound degree52) (sound degree56))) (join (sound degree60) (join (sound degree64) (sound degree68)))) (join (join (sound degree72) (join (sound degree76) (sound degree80))) (join (sound degree84) (join (sound degree88) (sound degree92))))))
end TuranK4Minus.ShapeChecks7.B0
