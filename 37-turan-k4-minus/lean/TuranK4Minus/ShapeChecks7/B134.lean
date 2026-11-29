import TuranK4Minus.FastGram
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B134
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five12864 : run (FastGram.check) 12864 4 = true := by decide +kernel
private theorem five12868 : run (FastGram.check) 12868 4 = true := by decide +kernel
private theorem five12872 : run (FastGram.check) 12872 4 = true := by decide +kernel
private theorem five12876 : run (FastGram.check) 12876 4 = true := by decide +kernel
private theorem five12880 : run (FastGram.check) 12880 4 = true := by decide +kernel
private theorem five12884 : run (FastGram.check) 12884 4 = true := by decide +kernel
private theorem five12888 : run (FastGram.check) 12888 4 = true := by decide +kernel
private theorem five12892 : run (FastGram.check) 12892 4 = true := by decide +kernel
private theorem five12896 : run (FastGram.check) 12896 4 = true := by decide +kernel
private theorem five12900 : run (FastGram.check) 12900 4 = true := by decide +kernel
private theorem five12904 : run (FastGram.check) 12904 4 = true := by decide +kernel
private theorem five12908 : run (FastGram.check) 12908 4 = true := by decide +kernel
private theorem five12912 : run (FastGram.check) 12912 4 = true := by decide +kernel
private theorem five12916 : run (FastGram.check) 12916 4 = true := by decide +kernel
private theorem five12920 : run (FastGram.check) 12920 4 = true := by decide +kernel
private theorem five12924 : run (FastGram.check) 12924 4 = true := by decide +kernel
private theorem five12928 : run (FastGram.check) 12928 4 = true := by decide +kernel
private theorem five12932 : run (FastGram.check) 12932 4 = true := by decide +kernel
private theorem five12936 : run (FastGram.check) 12936 4 = true := by decide +kernel
private theorem five12940 : run (FastGram.check) 12940 4 = true := by decide +kernel
private theorem five12944 : run (FastGram.check) 12944 4 = true := by decide +kernel
private theorem five12948 : run (FastGram.check) 12948 4 = true := by decide +kernel
private theorem five12952 : run (FastGram.check) 12952 4 = true := by decide +kernel
private theorem five12956 : run (FastGram.check) 12956 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 12864 12960 := by
  intro i lo hi
  rw [← FastGram.check_eq]
  exact ((join (join (join (join (sound five12864) (join (sound five12868) (sound five12872))) (join (sound five12876) (join (sound five12880) (sound five12884)))) (join (join (sound five12888) (join (sound five12892) (sound five12896))) (join (sound five12900) (join (sound five12904) (sound five12908))))) (join (join (join (sound five12912) (join (sound five12916) (sound five12920))) (join (sound five12924) (join (sound five12928) (sound five12932)))) (join (join (sound five12936) (join (sound five12940) (sound five12944))) (join (sound five12948) (join (sound five12952) (sound five12956)))))) : Span (FastGram.check) 12864 12960) i lo hi
end TuranK4Minus.ShapeChecks7.B134
