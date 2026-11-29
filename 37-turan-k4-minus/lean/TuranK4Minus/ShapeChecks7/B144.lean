import TuranK4Minus.FastGram
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B144
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five13824 : run (FastGram.check) 13824 4 = true := by decide +kernel
private theorem five13828 : run (FastGram.check) 13828 4 = true := by decide +kernel
private theorem five13832 : run (FastGram.check) 13832 4 = true := by decide +kernel
private theorem five13836 : run (FastGram.check) 13836 4 = true := by decide +kernel
private theorem five13840 : run (FastGram.check) 13840 4 = true := by decide +kernel
private theorem five13844 : run (FastGram.check) 13844 4 = true := by decide +kernel
private theorem five13848 : run (FastGram.check) 13848 4 = true := by decide +kernel
private theorem five13852 : run (FastGram.check) 13852 4 = true := by decide +kernel
private theorem five13856 : run (FastGram.check) 13856 4 = true := by decide +kernel
private theorem five13860 : run (FastGram.check) 13860 4 = true := by decide +kernel
private theorem five13864 : run (FastGram.check) 13864 4 = true := by decide +kernel
private theorem five13868 : run (FastGram.check) 13868 4 = true := by decide +kernel
private theorem five13872 : run (FastGram.check) 13872 4 = true := by decide +kernel
private theorem five13876 : run (FastGram.check) 13876 4 = true := by decide +kernel
private theorem five13880 : run (FastGram.check) 13880 4 = true := by decide +kernel
private theorem five13884 : run (FastGram.check) 13884 4 = true := by decide +kernel
private theorem five13888 : run (FastGram.check) 13888 4 = true := by decide +kernel
private theorem five13892 : run (FastGram.check) 13892 4 = true := by decide +kernel
private theorem five13896 : run (FastGram.check) 13896 4 = true := by decide +kernel
private theorem five13900 : run (FastGram.check) 13900 4 = true := by decide +kernel
private theorem five13904 : run (FastGram.check) 13904 4 = true := by decide +kernel
private theorem five13908 : run (FastGram.check) 13908 4 = true := by decide +kernel
private theorem five13912 : run (FastGram.check) 13912 4 = true := by decide +kernel
private theorem five13916 : run (FastGram.check) 13916 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 13824 13920 := by
  intro i lo hi
  rw [← FastGram.check_eq]
  exact ((join (join (join (join (sound five13824) (join (sound five13828) (sound five13832))) (join (sound five13836) (join (sound five13840) (sound five13844)))) (join (join (sound five13848) (join (sound five13852) (sound five13856))) (join (sound five13860) (join (sound five13864) (sound five13868))))) (join (join (join (sound five13872) (join (sound five13876) (sound five13880))) (join (sound five13884) (join (sound five13888) (sound five13892)))) (join (join (sound five13896) (join (sound five13900) (sound five13904))) (join (sound five13908) (join (sound five13912) (sound five13916)))))) : Span (FastGram.check) 13824 13920) i lo hi
end TuranK4Minus.ShapeChecks7.B144
