import TuranK4Minus.ShapeKernel
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B1
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem three96 : run (fastShapeOK .three) 96 4 = true := by decide +kernel
private theorem three100 : run (fastShapeOK .three) 100 4 = true := by decide +kernel
private theorem three104 : run (fastShapeOK .three) 104 4 = true := by decide +kernel
private theorem three108 : run (fastShapeOK .three) 108 4 = true := by decide +kernel
private theorem three112 : run (fastShapeOK .three) 112 4 = true := by decide +kernel
private theorem three116 : run (fastShapeOK .three) 116 4 = true := by decide +kernel
private theorem three120 : run (fastShapeOK .three) 120 4 = true := by decide +kernel
private theorem three124 : run (fastShapeOK .three) 124 4 = true := by decide +kernel
private theorem three128 : run (fastShapeOK .three) 128 4 = true := by decide +kernel
private theorem three132 : run (fastShapeOK .three) 132 4 = true := by decide +kernel
private theorem three136 : run (fastShapeOK .three) 136 4 = true := by decide +kernel
private theorem three140 : run (fastShapeOK .three) 140 4 = true := by decide +kernel
private theorem three144 : run (fastShapeOK .three) 144 4 = true := by decide +kernel
private theorem three148 : run (fastShapeOK .three) 148 4 = true := by decide +kernel
private theorem three152 : run (fastShapeOK .three) 152 4 = true := by decide +kernel
private theorem three156 : run (fastShapeOK .three) 156 4 = true := by decide +kernel
private theorem three160 : run (fastShapeOK .three) 160 4 = true := by decide +kernel
private theorem three164 : run (fastShapeOK .three) 164 4 = true := by decide +kernel
private theorem three168 : run (fastShapeOK .three) 168 4 = true := by decide +kernel
private theorem three172 : run (fastShapeOK .three) 172 4 = true := by decide +kernel
private theorem three176 : run (fastShapeOK .three) 176 4 = true := by decide +kernel
private theorem three180 : run (fastShapeOK .three) 180 4 = true := by decide +kernel
private theorem three184 : run (fastShapeOK .three) 184 4 = true := by decide +kernel
private theorem three188 : run (fastShapeOK .three) 188 4 = true := by decide +kernel
theorem three : Span (fastShapeOK .three) 96 192 := (join (join (join (join (sound three96) (join (sound three100) (sound three104))) (join (sound three108) (join (sound three112) (sound three116)))) (join (join (sound three120) (join (sound three124) (sound three128))) (join (sound three132) (join (sound three136) (sound three140))))) (join (join (join (sound three144) (join (sound three148) (sound three152))) (join (sound three156) (join (sound three160) (sound three164)))) (join (join (sound three168) (join (sound three172) (sound three176))) (join (sound three180) (join (sound three184) (sound three188))))))
private theorem five96 : run (fastShapeOK .five) 96 4 = true := by decide +kernel
private theorem five100 : run (fastShapeOK .five) 100 4 = true := by decide +kernel
private theorem five104 : run (fastShapeOK .five) 104 4 = true := by decide +kernel
private theorem five108 : run (fastShapeOK .five) 108 4 = true := by decide +kernel
private theorem five112 : run (fastShapeOK .five) 112 4 = true := by decide +kernel
private theorem five116 : run (fastShapeOK .five) 116 4 = true := by decide +kernel
private theorem five120 : run (fastShapeOK .five) 120 4 = true := by decide +kernel
private theorem five124 : run (fastShapeOK .five) 124 4 = true := by decide +kernel
private theorem five128 : run (fastShapeOK .five) 128 4 = true := by decide +kernel
private theorem five132 : run (fastShapeOK .five) 132 4 = true := by decide +kernel
private theorem five136 : run (fastShapeOK .five) 136 4 = true := by decide +kernel
private theorem five140 : run (fastShapeOK .five) 140 4 = true := by decide +kernel
private theorem five144 : run (fastShapeOK .five) 144 4 = true := by decide +kernel
private theorem five148 : run (fastShapeOK .five) 148 4 = true := by decide +kernel
private theorem five152 : run (fastShapeOK .five) 152 4 = true := by decide +kernel
private theorem five156 : run (fastShapeOK .five) 156 4 = true := by decide +kernel
private theorem five160 : run (fastShapeOK .five) 160 4 = true := by decide +kernel
private theorem five164 : run (fastShapeOK .five) 164 4 = true := by decide +kernel
private theorem five168 : run (fastShapeOK .five) 168 4 = true := by decide +kernel
private theorem five172 : run (fastShapeOK .five) 172 4 = true := by decide +kernel
private theorem five176 : run (fastShapeOK .five) 176 4 = true := by decide +kernel
private theorem five180 : run (fastShapeOK .five) 180 4 = true := by decide +kernel
private theorem five184 : run (fastShapeOK .five) 184 4 = true := by decide +kernel
private theorem five188 : run (fastShapeOK .five) 188 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 96 192 := (join (join (join (join (sound five96) (join (sound five100) (sound five104))) (join (sound five108) (join (sound five112) (sound five116)))) (join (join (sound five120) (join (sound five124) (sound five128))) (join (sound five132) (join (sound five136) (sound five140))))) (join (join (join (sound five144) (join (sound five148) (sound five152))) (join (sound five156) (join (sound five160) (sound five164)))) (join (join (sound five168) (join (sound five172) (sound five176))) (join (sound five180) (join (sound five184) (sound five188))))))
private theorem degree96 : run (fastShapeOK .degree) 96 4 = true := by decide +kernel
private theorem degree100 : run (fastShapeOK .degree) 100 4 = true := by decide +kernel
private theorem degree104 : run (fastShapeOK .degree) 104 4 = true := by decide +kernel
private theorem degree108 : run (fastShapeOK .degree) 108 4 = true := by decide +kernel
private theorem degree112 : run (fastShapeOK .degree) 112 4 = true := by decide +kernel
private theorem degree116 : run (fastShapeOK .degree) 116 4 = true := by decide +kernel
private theorem degree120 : run (fastShapeOK .degree) 120 4 = true := by decide +kernel
private theorem degree124 : run (fastShapeOK .degree) 124 4 = true := by decide +kernel
private theorem degree128 : run (fastShapeOK .degree) 128 4 = true := by decide +kernel
private theorem degree132 : run (fastShapeOK .degree) 132 4 = true := by decide +kernel
private theorem degree136 : run (fastShapeOK .degree) 136 4 = true := by decide +kernel
private theorem degree140 : run (fastShapeOK .degree) 140 4 = true := by decide +kernel
private theorem degree144 : run (fastShapeOK .degree) 144 4 = true := by decide +kernel
private theorem degree148 : run (fastShapeOK .degree) 148 2 = true := by decide +kernel
theorem degree : Span (fastShapeOK .degree) 96 150 := (join (join (join (sound degree96) (join (sound degree100) (sound degree104))) (join (join (sound degree108) (sound degree112)) (join (sound degree116) (sound degree120)))) (join (join (sound degree124) (join (sound degree128) (sound degree132))) (join (join (sound degree136) (sound degree140)) (join (sound degree144) (sound degree148)))))
end TuranK4Minus.ShapeChecks7.B1
