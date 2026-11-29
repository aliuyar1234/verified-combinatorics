import TuranK4Minus.FastGram
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B227
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five21792 : run (FastGram.check) 21792 4 = true := by decide +kernel
private theorem five21796 : run (FastGram.check) 21796 4 = true := by decide +kernel
private theorem five21800 : run (FastGram.check) 21800 4 = true := by decide +kernel
private theorem five21804 : run (FastGram.check) 21804 4 = true := by decide +kernel
private theorem five21808 : run (FastGram.check) 21808 4 = true := by decide +kernel
private theorem five21812 : run (FastGram.check) 21812 4 = true := by decide +kernel
private theorem five21816 : run (FastGram.check) 21816 4 = true := by decide +kernel
private theorem five21820 : run (FastGram.check) 21820 4 = true := by decide +kernel
private theorem five21824 : run (FastGram.check) 21824 4 = true := by decide +kernel
private theorem five21828 : run (FastGram.check) 21828 4 = true := by decide +kernel
private theorem five21832 : run (FastGram.check) 21832 4 = true := by decide +kernel
private theorem five21836 : run (FastGram.check) 21836 4 = true := by decide +kernel
private theorem five21840 : run (FastGram.check) 21840 4 = true := by decide +kernel
private theorem five21844 : run (FastGram.check) 21844 4 = true := by decide +kernel
private theorem five21848 : run (FastGram.check) 21848 4 = true := by decide +kernel
private theorem five21852 : run (FastGram.check) 21852 4 = true := by decide +kernel
private theorem five21856 : run (FastGram.check) 21856 4 = true := by decide +kernel
private theorem five21860 : run (FastGram.check) 21860 4 = true := by decide +kernel
private theorem five21864 : run (FastGram.check) 21864 4 = true := by decide +kernel
private theorem five21868 : run (FastGram.check) 21868 4 = true := by decide +kernel
private theorem five21872 : run (FastGram.check) 21872 4 = true := by decide +kernel
private theorem five21876 : run (FastGram.check) 21876 4 = true := by decide +kernel
private theorem five21880 : run (FastGram.check) 21880 4 = true := by decide +kernel
private theorem five21884 : run (FastGram.check) 21884 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 21792 21888 := by
  intro i lo hi
  rw [← FastGram.check_eq]
  exact ((join (join (join (join (sound five21792) (join (sound five21796) (sound five21800))) (join (sound five21804) (join (sound five21808) (sound five21812)))) (join (join (sound five21816) (join (sound five21820) (sound five21824))) (join (sound five21828) (join (sound five21832) (sound five21836))))) (join (join (join (sound five21840) (join (sound five21844) (sound five21848))) (join (sound five21852) (join (sound five21856) (sound five21860)))) (join (join (sound five21864) (join (sound five21868) (sound five21872))) (join (sound five21876) (join (sound five21880) (sound five21884)))))) : Span (FastGram.check) 21792 21888) i lo hi
end TuranK4Minus.ShapeChecks7.B227
