import TuranK4Minus.FastGram
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B113
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five10848 : run (FastGram.check) 10848 4 = true := by decide +kernel
private theorem five10852 : run (FastGram.check) 10852 4 = true := by decide +kernel
private theorem five10856 : run (FastGram.check) 10856 4 = true := by decide +kernel
private theorem five10860 : run (FastGram.check) 10860 4 = true := by decide +kernel
private theorem five10864 : run (FastGram.check) 10864 4 = true := by decide +kernel
private theorem five10868 : run (FastGram.check) 10868 4 = true := by decide +kernel
private theorem five10872 : run (FastGram.check) 10872 4 = true := by decide +kernel
private theorem five10876 : run (FastGram.check) 10876 4 = true := by decide +kernel
private theorem five10880 : run (FastGram.check) 10880 4 = true := by decide +kernel
private theorem five10884 : run (FastGram.check) 10884 4 = true := by decide +kernel
private theorem five10888 : run (FastGram.check) 10888 4 = true := by decide +kernel
private theorem five10892 : run (FastGram.check) 10892 4 = true := by decide +kernel
private theorem five10896 : run (FastGram.check) 10896 4 = true := by decide +kernel
private theorem five10900 : run (FastGram.check) 10900 4 = true := by decide +kernel
private theorem five10904 : run (FastGram.check) 10904 4 = true := by decide +kernel
private theorem five10908 : run (FastGram.check) 10908 4 = true := by decide +kernel
private theorem five10912 : run (FastGram.check) 10912 4 = true := by decide +kernel
private theorem five10916 : run (FastGram.check) 10916 4 = true := by decide +kernel
private theorem five10920 : run (FastGram.check) 10920 4 = true := by decide +kernel
private theorem five10924 : run (FastGram.check) 10924 4 = true := by decide +kernel
private theorem five10928 : run (FastGram.check) 10928 4 = true := by decide +kernel
private theorem five10932 : run (FastGram.check) 10932 4 = true := by decide +kernel
private theorem five10936 : run (FastGram.check) 10936 4 = true := by decide +kernel
private theorem five10940 : run (FastGram.check) 10940 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 10848 10944 := by
  intro i lo hi
  rw [← FastGram.check_eq]
  exact ((join (join (join (join (sound five10848) (join (sound five10852) (sound five10856))) (join (sound five10860) (join (sound five10864) (sound five10868)))) (join (join (sound five10872) (join (sound five10876) (sound five10880))) (join (sound five10884) (join (sound five10888) (sound five10892))))) (join (join (join (sound five10896) (join (sound five10900) (sound five10904))) (join (sound five10908) (join (sound five10912) (sound five10916)))) (join (join (sound five10920) (join (sound five10924) (sound five10928))) (join (sound five10932) (join (sound five10936) (sound five10940)))))) : Span (FastGram.check) 10848 10944) i lo hi
end TuranK4Minus.ShapeChecks7.B113
