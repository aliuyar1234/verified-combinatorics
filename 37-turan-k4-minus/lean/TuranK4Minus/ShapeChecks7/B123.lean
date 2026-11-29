import TuranK4Minus.FastGram
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B123
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five11808 : run (FastGram.check) 11808 4 = true := by decide +kernel
private theorem five11812 : run (FastGram.check) 11812 4 = true := by decide +kernel
private theorem five11816 : run (FastGram.check) 11816 4 = true := by decide +kernel
private theorem five11820 : run (FastGram.check) 11820 4 = true := by decide +kernel
private theorem five11824 : run (FastGram.check) 11824 4 = true := by decide +kernel
private theorem five11828 : run (FastGram.check) 11828 4 = true := by decide +kernel
private theorem five11832 : run (FastGram.check) 11832 4 = true := by decide +kernel
private theorem five11836 : run (FastGram.check) 11836 4 = true := by decide +kernel
private theorem five11840 : run (FastGram.check) 11840 4 = true := by decide +kernel
private theorem five11844 : run (FastGram.check) 11844 4 = true := by decide +kernel
private theorem five11848 : run (FastGram.check) 11848 4 = true := by decide +kernel
private theorem five11852 : run (FastGram.check) 11852 4 = true := by decide +kernel
private theorem five11856 : run (FastGram.check) 11856 4 = true := by decide +kernel
private theorem five11860 : run (FastGram.check) 11860 4 = true := by decide +kernel
private theorem five11864 : run (FastGram.check) 11864 4 = true := by decide +kernel
private theorem five11868 : run (FastGram.check) 11868 4 = true := by decide +kernel
private theorem five11872 : run (FastGram.check) 11872 4 = true := by decide +kernel
private theorem five11876 : run (FastGram.check) 11876 4 = true := by decide +kernel
private theorem five11880 : run (FastGram.check) 11880 4 = true := by decide +kernel
private theorem five11884 : run (FastGram.check) 11884 4 = true := by decide +kernel
private theorem five11888 : run (FastGram.check) 11888 4 = true := by decide +kernel
private theorem five11892 : run (FastGram.check) 11892 4 = true := by decide +kernel
private theorem five11896 : run (FastGram.check) 11896 4 = true := by decide +kernel
private theorem five11900 : run (FastGram.check) 11900 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 11808 11904 := by
  intro i lo hi
  rw [← FastGram.check_eq]
  exact ((join (join (join (join (sound five11808) (join (sound five11812) (sound five11816))) (join (sound five11820) (join (sound five11824) (sound five11828)))) (join (join (sound five11832) (join (sound five11836) (sound five11840))) (join (sound five11844) (join (sound five11848) (sound five11852))))) (join (join (join (sound five11856) (join (sound five11860) (sound five11864))) (join (sound five11868) (join (sound five11872) (sound five11876)))) (join (join (sound five11880) (join (sound five11884) (sound five11888))) (join (sound five11892) (join (sound five11896) (sound five11900)))))) : Span (FastGram.check) 11808 11904) i lo hi
end TuranK4Minus.ShapeChecks7.B123
