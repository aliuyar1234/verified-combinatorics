import TuranK4Minus.FastGram
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B153
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five14688 : run (FastGram.check) 14688 4 = true := by decide +kernel
private theorem five14692 : run (FastGram.check) 14692 4 = true := by decide +kernel
private theorem five14696 : run (FastGram.check) 14696 4 = true := by decide +kernel
private theorem five14700 : run (FastGram.check) 14700 4 = true := by decide +kernel
private theorem five14704 : run (FastGram.check) 14704 4 = true := by decide +kernel
private theorem five14708 : run (FastGram.check) 14708 4 = true := by decide +kernel
private theorem five14712 : run (FastGram.check) 14712 4 = true := by decide +kernel
private theorem five14716 : run (FastGram.check) 14716 4 = true := by decide +kernel
private theorem five14720 : run (FastGram.check) 14720 4 = true := by decide +kernel
private theorem five14724 : run (FastGram.check) 14724 4 = true := by decide +kernel
private theorem five14728 : run (FastGram.check) 14728 4 = true := by decide +kernel
private theorem five14732 : run (FastGram.check) 14732 4 = true := by decide +kernel
private theorem five14736 : run (FastGram.check) 14736 4 = true := by decide +kernel
private theorem five14740 : run (FastGram.check) 14740 4 = true := by decide +kernel
private theorem five14744 : run (FastGram.check) 14744 4 = true := by decide +kernel
private theorem five14748 : run (FastGram.check) 14748 4 = true := by decide +kernel
private theorem five14752 : run (FastGram.check) 14752 4 = true := by decide +kernel
private theorem five14756 : run (FastGram.check) 14756 4 = true := by decide +kernel
private theorem five14760 : run (FastGram.check) 14760 4 = true := by decide +kernel
private theorem five14764 : run (FastGram.check) 14764 4 = true := by decide +kernel
private theorem five14768 : run (FastGram.check) 14768 4 = true := by decide +kernel
private theorem five14772 : run (FastGram.check) 14772 4 = true := by decide +kernel
private theorem five14776 : run (FastGram.check) 14776 4 = true := by decide +kernel
private theorem five14780 : run (FastGram.check) 14780 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 14688 14784 := by
  intro i lo hi
  rw [← FastGram.check_eq]
  exact ((join (join (join (join (sound five14688) (join (sound five14692) (sound five14696))) (join (sound five14700) (join (sound five14704) (sound five14708)))) (join (join (sound five14712) (join (sound five14716) (sound five14720))) (join (sound five14724) (join (sound five14728) (sound five14732))))) (join (join (join (sound five14736) (join (sound five14740) (sound five14744))) (join (sound five14748) (join (sound five14752) (sound five14756)))) (join (join (sound five14760) (join (sound five14764) (sound five14768))) (join (sound five14772) (join (sound five14776) (sound five14780)))))) : Span (FastGram.check) 14688 14784) i lo hi
end TuranK4Minus.ShapeChecks7.B153
