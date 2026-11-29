import TuranK4Minus.FastGram
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B186
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five17856 : run (FastGram.check) 17856 4 = true := by decide +kernel
private theorem five17860 : run (FastGram.check) 17860 4 = true := by decide +kernel
private theorem five17864 : run (FastGram.check) 17864 4 = true := by decide +kernel
private theorem five17868 : run (FastGram.check) 17868 4 = true := by decide +kernel
private theorem five17872 : run (FastGram.check) 17872 4 = true := by decide +kernel
private theorem five17876 : run (FastGram.check) 17876 4 = true := by decide +kernel
private theorem five17880 : run (FastGram.check) 17880 4 = true := by decide +kernel
private theorem five17884 : run (FastGram.check) 17884 4 = true := by decide +kernel
private theorem five17888 : run (FastGram.check) 17888 4 = true := by decide +kernel
private theorem five17892 : run (FastGram.check) 17892 4 = true := by decide +kernel
private theorem five17896 : run (FastGram.check) 17896 4 = true := by decide +kernel
private theorem five17900 : run (FastGram.check) 17900 4 = true := by decide +kernel
private theorem five17904 : run (FastGram.check) 17904 4 = true := by decide +kernel
private theorem five17908 : run (FastGram.check) 17908 4 = true := by decide +kernel
private theorem five17912 : run (FastGram.check) 17912 4 = true := by decide +kernel
private theorem five17916 : run (FastGram.check) 17916 4 = true := by decide +kernel
private theorem five17920 : run (FastGram.check) 17920 4 = true := by decide +kernel
private theorem five17924 : run (FastGram.check) 17924 4 = true := by decide +kernel
private theorem five17928 : run (FastGram.check) 17928 4 = true := by decide +kernel
private theorem five17932 : run (FastGram.check) 17932 4 = true := by decide +kernel
private theorem five17936 : run (FastGram.check) 17936 4 = true := by decide +kernel
private theorem five17940 : run (FastGram.check) 17940 4 = true := by decide +kernel
private theorem five17944 : run (FastGram.check) 17944 4 = true := by decide +kernel
private theorem five17948 : run (FastGram.check) 17948 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 17856 17952 := by
  intro i lo hi
  rw [← FastGram.check_eq]
  exact ((join (join (join (join (sound five17856) (join (sound five17860) (sound five17864))) (join (sound five17868) (join (sound five17872) (sound five17876)))) (join (join (sound five17880) (join (sound five17884) (sound five17888))) (join (sound five17892) (join (sound five17896) (sound five17900))))) (join (join (join (sound five17904) (join (sound five17908) (sound five17912))) (join (sound five17916) (join (sound five17920) (sound five17924)))) (join (join (sound five17928) (join (sound five17932) (sound five17936))) (join (sound five17940) (join (sound five17944) (sound five17948)))))) : Span (FastGram.check) 17856 17952) i lo hi
end TuranK4Minus.ShapeChecks7.B186
