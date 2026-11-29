import TuranK4Minus.FastFive
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B71
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five6816 : run (FastFive.check .five) 6816 4 = true := by decide +kernel
private theorem five6820 : run (FastFive.check .five) 6820 4 = true := by decide +kernel
private theorem five6824 : run (FastFive.check .five) 6824 4 = true := by decide +kernel
private theorem five6828 : run (FastFive.check .five) 6828 4 = true := by decide +kernel
private theorem five6832 : run (FastFive.check .five) 6832 4 = true := by decide +kernel
private theorem five6836 : run (FastFive.check .five) 6836 4 = true := by decide +kernel
private theorem five6840 : run (FastFive.check .five) 6840 4 = true := by decide +kernel
private theorem five6844 : run (FastFive.check .five) 6844 4 = true := by decide +kernel
private theorem five6848 : run (FastFive.check .five) 6848 4 = true := by decide +kernel
private theorem five6852 : run (FastFive.check .five) 6852 4 = true := by decide +kernel
private theorem five6856 : run (FastFive.check .five) 6856 4 = true := by decide +kernel
private theorem five6860 : run (FastFive.check .five) 6860 4 = true := by decide +kernel
private theorem five6864 : run (FastFive.check .five) 6864 4 = true := by decide +kernel
private theorem five6868 : run (FastFive.check .five) 6868 4 = true := by decide +kernel
private theorem five6872 : run (FastFive.check .five) 6872 4 = true := by decide +kernel
private theorem five6876 : run (FastFive.check .five) 6876 4 = true := by decide +kernel
private theorem five6880 : run (FastFive.check .five) 6880 4 = true := by decide +kernel
private theorem five6884 : run (FastFive.check .five) 6884 4 = true := by decide +kernel
private theorem five6888 : run (FastFive.check .five) 6888 4 = true := by decide +kernel
private theorem five6892 : run (FastFive.check .five) 6892 4 = true := by decide +kernel
private theorem five6896 : run (FastFive.check .five) 6896 4 = true := by decide +kernel
private theorem five6900 : run (FastFive.check .five) 6900 4 = true := by decide +kernel
private theorem five6904 : run (FastFive.check .five) 6904 4 = true := by decide +kernel
private theorem five6908 : run (FastFive.check .five) 6908 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 6816 6912 := by
  intro i lo hi
  rw [← FastFive.check_eq]
  exact ((join (join (join (join (sound five6816) (join (sound five6820) (sound five6824))) (join (sound five6828) (join (sound five6832) (sound five6836)))) (join (join (sound five6840) (join (sound five6844) (sound five6848))) (join (sound five6852) (join (sound five6856) (sound five6860))))) (join (join (join (sound five6864) (join (sound five6868) (sound five6872))) (join (sound five6876) (join (sound five6880) (sound five6884)))) (join (join (sound five6888) (join (sound five6892) (sound five6896))) (join (sound five6900) (join (sound five6904) (sound five6908)))))) : Span (FastFive.check .five) 6816 6912) i lo hi
end TuranK4Minus.ShapeChecks7.B71
