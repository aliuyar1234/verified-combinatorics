import TuranK4Minus.FastGram
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B154
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five14784 : run (FastGram.check) 14784 4 = true := by decide +kernel
private theorem five14788 : run (FastGram.check) 14788 4 = true := by decide +kernel
private theorem five14792 : run (FastGram.check) 14792 4 = true := by decide +kernel
private theorem five14796 : run (FastGram.check) 14796 4 = true := by decide +kernel
private theorem five14800 : run (FastGram.check) 14800 4 = true := by decide +kernel
private theorem five14804 : run (FastGram.check) 14804 4 = true := by decide +kernel
private theorem five14808 : run (FastGram.check) 14808 4 = true := by decide +kernel
private theorem five14812 : run (FastGram.check) 14812 4 = true := by decide +kernel
private theorem five14816 : run (FastGram.check) 14816 4 = true := by decide +kernel
private theorem five14820 : run (FastGram.check) 14820 4 = true := by decide +kernel
private theorem five14824 : run (FastGram.check) 14824 4 = true := by decide +kernel
private theorem five14828 : run (FastGram.check) 14828 4 = true := by decide +kernel
private theorem five14832 : run (FastGram.check) 14832 4 = true := by decide +kernel
private theorem five14836 : run (FastGram.check) 14836 4 = true := by decide +kernel
private theorem five14840 : run (FastGram.check) 14840 4 = true := by decide +kernel
private theorem five14844 : run (FastGram.check) 14844 4 = true := by decide +kernel
private theorem five14848 : run (FastGram.check) 14848 4 = true := by decide +kernel
private theorem five14852 : run (FastGram.check) 14852 4 = true := by decide +kernel
private theorem five14856 : run (FastGram.check) 14856 4 = true := by decide +kernel
private theorem five14860 : run (FastGram.check) 14860 4 = true := by decide +kernel
private theorem five14864 : run (FastGram.check) 14864 4 = true := by decide +kernel
private theorem five14868 : run (FastGram.check) 14868 4 = true := by decide +kernel
private theorem five14872 : run (FastGram.check) 14872 4 = true := by decide +kernel
private theorem five14876 : run (FastGram.check) 14876 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 14784 14880 := by
  intro i lo hi
  rw [← FastGram.check_eq]
  exact ((join (join (join (join (sound five14784) (join (sound five14788) (sound five14792))) (join (sound five14796) (join (sound five14800) (sound five14804)))) (join (join (sound five14808) (join (sound five14812) (sound five14816))) (join (sound five14820) (join (sound five14824) (sound five14828))))) (join (join (join (sound five14832) (join (sound five14836) (sound five14840))) (join (sound five14844) (join (sound five14848) (sound five14852)))) (join (join (sound five14856) (join (sound five14860) (sound five14864))) (join (sound five14868) (join (sound five14872) (sound five14876)))))) : Span (FastGram.check) 14784 14880) i lo hi
end TuranK4Minus.ShapeChecks7.B154
