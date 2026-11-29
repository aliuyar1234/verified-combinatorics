import TuranK4Minus.FastGram
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B165
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five15840 : run (FastGram.check) 15840 4 = true := by decide +kernel
private theorem five15844 : run (FastGram.check) 15844 4 = true := by decide +kernel
private theorem five15848 : run (FastGram.check) 15848 4 = true := by decide +kernel
private theorem five15852 : run (FastGram.check) 15852 4 = true := by decide +kernel
private theorem five15856 : run (FastGram.check) 15856 4 = true := by decide +kernel
private theorem five15860 : run (FastGram.check) 15860 4 = true := by decide +kernel
private theorem five15864 : run (FastGram.check) 15864 4 = true := by decide +kernel
private theorem five15868 : run (FastGram.check) 15868 4 = true := by decide +kernel
private theorem five15872 : run (FastGram.check) 15872 4 = true := by decide +kernel
private theorem five15876 : run (FastGram.check) 15876 4 = true := by decide +kernel
private theorem five15880 : run (FastGram.check) 15880 4 = true := by decide +kernel
private theorem five15884 : run (FastGram.check) 15884 4 = true := by decide +kernel
private theorem five15888 : run (FastGram.check) 15888 4 = true := by decide +kernel
private theorem five15892 : run (FastGram.check) 15892 4 = true := by decide +kernel
private theorem five15896 : run (FastGram.check) 15896 4 = true := by decide +kernel
private theorem five15900 : run (FastGram.check) 15900 4 = true := by decide +kernel
private theorem five15904 : run (FastGram.check) 15904 4 = true := by decide +kernel
private theorem five15908 : run (FastGram.check) 15908 4 = true := by decide +kernel
private theorem five15912 : run (FastGram.check) 15912 4 = true := by decide +kernel
private theorem five15916 : run (FastGram.check) 15916 4 = true := by decide +kernel
private theorem five15920 : run (FastGram.check) 15920 4 = true := by decide +kernel
private theorem five15924 : run (FastGram.check) 15924 4 = true := by decide +kernel
private theorem five15928 : run (FastGram.check) 15928 4 = true := by decide +kernel
private theorem five15932 : run (FastGram.check) 15932 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 15840 15936 := by
  intro i lo hi
  rw [← FastGram.check_eq]
  exact ((join (join (join (join (sound five15840) (join (sound five15844) (sound five15848))) (join (sound five15852) (join (sound five15856) (sound five15860)))) (join (join (sound five15864) (join (sound five15868) (sound five15872))) (join (sound five15876) (join (sound five15880) (sound five15884))))) (join (join (join (sound five15888) (join (sound five15892) (sound five15896))) (join (sound five15900) (join (sound five15904) (sound five15908)))) (join (join (sound five15912) (join (sound five15916) (sound five15920))) (join (sound five15924) (join (sound five15928) (sound five15932)))))) : Span (FastGram.check) 15840 15936) i lo hi
end TuranK4Minus.ShapeChecks7.B165
