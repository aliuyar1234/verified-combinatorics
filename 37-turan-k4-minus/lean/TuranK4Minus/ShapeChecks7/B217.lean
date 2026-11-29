import TuranK4Minus.FastGram
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B217
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five20832 : run (FastGram.check) 20832 4 = true := by decide +kernel
private theorem five20836 : run (FastGram.check) 20836 4 = true := by decide +kernel
private theorem five20840 : run (FastGram.check) 20840 4 = true := by decide +kernel
private theorem five20844 : run (FastGram.check) 20844 4 = true := by decide +kernel
private theorem five20848 : run (FastGram.check) 20848 4 = true := by decide +kernel
private theorem five20852 : run (FastGram.check) 20852 4 = true := by decide +kernel
private theorem five20856 : run (FastGram.check) 20856 4 = true := by decide +kernel
private theorem five20860 : run (FastGram.check) 20860 4 = true := by decide +kernel
private theorem five20864 : run (FastGram.check) 20864 4 = true := by decide +kernel
private theorem five20868 : run (FastGram.check) 20868 4 = true := by decide +kernel
private theorem five20872 : run (FastGram.check) 20872 4 = true := by decide +kernel
private theorem five20876 : run (FastGram.check) 20876 4 = true := by decide +kernel
private theorem five20880 : run (FastGram.check) 20880 4 = true := by decide +kernel
private theorem five20884 : run (FastGram.check) 20884 4 = true := by decide +kernel
private theorem five20888 : run (FastGram.check) 20888 4 = true := by decide +kernel
private theorem five20892 : run (FastGram.check) 20892 4 = true := by decide +kernel
private theorem five20896 : run (FastGram.check) 20896 4 = true := by decide +kernel
private theorem five20900 : run (FastGram.check) 20900 4 = true := by decide +kernel
private theorem five20904 : run (FastGram.check) 20904 4 = true := by decide +kernel
private theorem five20908 : run (FastGram.check) 20908 4 = true := by decide +kernel
private theorem five20912 : run (FastGram.check) 20912 4 = true := by decide +kernel
private theorem five20916 : run (FastGram.check) 20916 4 = true := by decide +kernel
private theorem five20920 : run (FastGram.check) 20920 4 = true := by decide +kernel
private theorem five20924 : run (FastGram.check) 20924 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 20832 20928 := by
  intro i lo hi
  rw [← FastGram.check_eq]
  exact ((join (join (join (join (sound five20832) (join (sound five20836) (sound five20840))) (join (sound five20844) (join (sound five20848) (sound five20852)))) (join (join (sound five20856) (join (sound five20860) (sound five20864))) (join (sound five20868) (join (sound five20872) (sound five20876))))) (join (join (join (sound five20880) (join (sound five20884) (sound five20888))) (join (sound five20892) (join (sound five20896) (sound five20900)))) (join (join (sound five20904) (join (sound five20908) (sound five20912))) (join (sound five20916) (join (sound five20920) (sound five20924)))))) : Span (FastGram.check) 20832 20928) i lo hi
end TuranK4Minus.ShapeChecks7.B217
