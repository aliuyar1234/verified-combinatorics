import TuranK4Minus.FastGram
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B126
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five12096 : run (FastGram.check) 12096 4 = true := by decide +kernel
private theorem five12100 : run (FastGram.check) 12100 4 = true := by decide +kernel
private theorem five12104 : run (FastGram.check) 12104 4 = true := by decide +kernel
private theorem five12108 : run (FastGram.check) 12108 4 = true := by decide +kernel
private theorem five12112 : run (FastGram.check) 12112 4 = true := by decide +kernel
private theorem five12116 : run (FastGram.check) 12116 4 = true := by decide +kernel
private theorem five12120 : run (FastGram.check) 12120 4 = true := by decide +kernel
private theorem five12124 : run (FastGram.check) 12124 4 = true := by decide +kernel
private theorem five12128 : run (FastGram.check) 12128 4 = true := by decide +kernel
private theorem five12132 : run (FastGram.check) 12132 4 = true := by decide +kernel
private theorem five12136 : run (FastGram.check) 12136 4 = true := by decide +kernel
private theorem five12140 : run (FastGram.check) 12140 4 = true := by decide +kernel
private theorem five12144 : run (FastGram.check) 12144 4 = true := by decide +kernel
private theorem five12148 : run (FastGram.check) 12148 4 = true := by decide +kernel
private theorem five12152 : run (FastGram.check) 12152 4 = true := by decide +kernel
private theorem five12156 : run (FastGram.check) 12156 4 = true := by decide +kernel
private theorem five12160 : run (FastGram.check) 12160 4 = true := by decide +kernel
private theorem five12164 : run (FastGram.check) 12164 4 = true := by decide +kernel
private theorem five12168 : run (FastGram.check) 12168 4 = true := by decide +kernel
private theorem five12172 : run (FastGram.check) 12172 4 = true := by decide +kernel
private theorem five12176 : run (FastGram.check) 12176 4 = true := by decide +kernel
private theorem five12180 : run (FastGram.check) 12180 4 = true := by decide +kernel
private theorem five12184 : run (FastGram.check) 12184 4 = true := by decide +kernel
private theorem five12188 : run (FastGram.check) 12188 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 12096 12192 := by
  intro i lo hi
  rw [← FastGram.check_eq]
  exact ((join (join (join (join (sound five12096) (join (sound five12100) (sound five12104))) (join (sound five12108) (join (sound five12112) (sound five12116)))) (join (join (sound five12120) (join (sound five12124) (sound five12128))) (join (sound five12132) (join (sound five12136) (sound five12140))))) (join (join (join (sound five12144) (join (sound five12148) (sound five12152))) (join (sound five12156) (join (sound five12160) (sound five12164)))) (join (join (sound five12168) (join (sound five12172) (sound five12176))) (join (sound five12180) (join (sound five12184) (sound five12188)))))) : Span (FastGram.check) 12096 12192) i lo hi
end TuranK4Minus.ShapeChecks7.B126
