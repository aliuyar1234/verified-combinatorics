import TuranK4Minus.FastGram
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B133
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five12768 : run (FastGram.check) 12768 4 = true := by decide +kernel
private theorem five12772 : run (FastGram.check) 12772 4 = true := by decide +kernel
private theorem five12776 : run (FastGram.check) 12776 4 = true := by decide +kernel
private theorem five12780 : run (FastGram.check) 12780 4 = true := by decide +kernel
private theorem five12784 : run (FastGram.check) 12784 4 = true := by decide +kernel
private theorem five12788 : run (FastGram.check) 12788 4 = true := by decide +kernel
private theorem five12792 : run (FastGram.check) 12792 4 = true := by decide +kernel
private theorem five12796 : run (FastGram.check) 12796 4 = true := by decide +kernel
private theorem five12800 : run (FastGram.check) 12800 4 = true := by decide +kernel
private theorem five12804 : run (FastGram.check) 12804 4 = true := by decide +kernel
private theorem five12808 : run (FastGram.check) 12808 4 = true := by decide +kernel
private theorem five12812 : run (FastGram.check) 12812 4 = true := by decide +kernel
private theorem five12816 : run (FastGram.check) 12816 4 = true := by decide +kernel
private theorem five12820 : run (FastGram.check) 12820 4 = true := by decide +kernel
private theorem five12824 : run (FastGram.check) 12824 4 = true := by decide +kernel
private theorem five12828 : run (FastGram.check) 12828 4 = true := by decide +kernel
private theorem five12832 : run (FastGram.check) 12832 4 = true := by decide +kernel
private theorem five12836 : run (FastGram.check) 12836 4 = true := by decide +kernel
private theorem five12840 : run (FastGram.check) 12840 4 = true := by decide +kernel
private theorem five12844 : run (FastGram.check) 12844 4 = true := by decide +kernel
private theorem five12848 : run (FastGram.check) 12848 4 = true := by decide +kernel
private theorem five12852 : run (FastGram.check) 12852 4 = true := by decide +kernel
private theorem five12856 : run (FastGram.check) 12856 4 = true := by decide +kernel
private theorem five12860 : run (FastGram.check) 12860 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 12768 12864 := by
  intro i lo hi
  rw [← FastGram.check_eq]
  exact ((join (join (join (join (sound five12768) (join (sound five12772) (sound five12776))) (join (sound five12780) (join (sound five12784) (sound five12788)))) (join (join (sound five12792) (join (sound five12796) (sound five12800))) (join (sound five12804) (join (sound five12808) (sound five12812))))) (join (join (join (sound five12816) (join (sound five12820) (sound five12824))) (join (sound five12828) (join (sound five12832) (sound five12836)))) (join (join (sound five12840) (join (sound five12844) (sound five12848))) (join (sound five12852) (join (sound five12856) (sound five12860)))))) : Span (FastGram.check) 12768 12864) i lo hi
end TuranK4Minus.ShapeChecks7.B133
