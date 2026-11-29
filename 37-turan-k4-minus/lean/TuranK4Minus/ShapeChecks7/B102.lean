import TuranK4Minus.FastGram
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B102
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five9792 : run (FastGram.check) 9792 4 = true := by decide +kernel
private theorem five9796 : run (FastGram.check) 9796 4 = true := by decide +kernel
private theorem five9800 : run (FastGram.check) 9800 4 = true := by decide +kernel
private theorem five9804 : run (FastGram.check) 9804 4 = true := by decide +kernel
private theorem five9808 : run (FastGram.check) 9808 4 = true := by decide +kernel
private theorem five9812 : run (FastGram.check) 9812 4 = true := by decide +kernel
private theorem five9816 : run (FastGram.check) 9816 4 = true := by decide +kernel
private theorem five9820 : run (FastGram.check) 9820 4 = true := by decide +kernel
private theorem five9824 : run (FastGram.check) 9824 4 = true := by decide +kernel
private theorem five9828 : run (FastGram.check) 9828 4 = true := by decide +kernel
private theorem five9832 : run (FastGram.check) 9832 4 = true := by decide +kernel
private theorem five9836 : run (FastGram.check) 9836 4 = true := by decide +kernel
private theorem five9840 : run (FastGram.check) 9840 4 = true := by decide +kernel
private theorem five9844 : run (FastGram.check) 9844 4 = true := by decide +kernel
private theorem five9848 : run (FastGram.check) 9848 4 = true := by decide +kernel
private theorem five9852 : run (FastGram.check) 9852 4 = true := by decide +kernel
private theorem five9856 : run (FastGram.check) 9856 4 = true := by decide +kernel
private theorem five9860 : run (FastGram.check) 9860 4 = true := by decide +kernel
private theorem five9864 : run (FastGram.check) 9864 4 = true := by decide +kernel
private theorem five9868 : run (FastGram.check) 9868 4 = true := by decide +kernel
private theorem five9872 : run (FastGram.check) 9872 4 = true := by decide +kernel
private theorem five9876 : run (FastGram.check) 9876 4 = true := by decide +kernel
private theorem five9880 : run (FastGram.check) 9880 4 = true := by decide +kernel
private theorem five9884 : run (FastGram.check) 9884 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 9792 9888 := by
  intro i lo hi
  rw [← FastGram.check_eq]
  exact ((join (join (join (join (sound five9792) (join (sound five9796) (sound five9800))) (join (sound five9804) (join (sound five9808) (sound five9812)))) (join (join (sound five9816) (join (sound five9820) (sound five9824))) (join (sound five9828) (join (sound five9832) (sound five9836))))) (join (join (join (sound five9840) (join (sound five9844) (sound five9848))) (join (sound five9852) (join (sound five9856) (sound five9860)))) (join (join (sound five9864) (join (sound five9868) (sound five9872))) (join (sound five9876) (join (sound five9880) (sound five9884)))))) : Span (FastGram.check) 9792 9888) i lo hi
end TuranK4Minus.ShapeChecks7.B102
