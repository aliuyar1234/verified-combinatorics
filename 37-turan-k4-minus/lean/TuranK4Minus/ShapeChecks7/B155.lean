import TuranK4Minus.FastGram
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B155
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five14880 : run (FastGram.check) 14880 4 = true := by decide +kernel
private theorem five14884 : run (FastGram.check) 14884 4 = true := by decide +kernel
private theorem five14888 : run (FastGram.check) 14888 4 = true := by decide +kernel
private theorem five14892 : run (FastGram.check) 14892 4 = true := by decide +kernel
private theorem five14896 : run (FastGram.check) 14896 4 = true := by decide +kernel
private theorem five14900 : run (FastGram.check) 14900 4 = true := by decide +kernel
private theorem five14904 : run (FastGram.check) 14904 4 = true := by decide +kernel
private theorem five14908 : run (FastGram.check) 14908 4 = true := by decide +kernel
private theorem five14912 : run (FastGram.check) 14912 4 = true := by decide +kernel
private theorem five14916 : run (FastGram.check) 14916 4 = true := by decide +kernel
private theorem five14920 : run (FastGram.check) 14920 4 = true := by decide +kernel
private theorem five14924 : run (FastGram.check) 14924 4 = true := by decide +kernel
private theorem five14928 : run (FastGram.check) 14928 4 = true := by decide +kernel
private theorem five14932 : run (FastGram.check) 14932 4 = true := by decide +kernel
private theorem five14936 : run (FastGram.check) 14936 4 = true := by decide +kernel
private theorem five14940 : run (FastGram.check) 14940 4 = true := by decide +kernel
private theorem five14944 : run (FastGram.check) 14944 4 = true := by decide +kernel
private theorem five14948 : run (FastGram.check) 14948 4 = true := by decide +kernel
private theorem five14952 : run (FastGram.check) 14952 4 = true := by decide +kernel
private theorem five14956 : run (FastGram.check) 14956 4 = true := by decide +kernel
private theorem five14960 : run (FastGram.check) 14960 4 = true := by decide +kernel
private theorem five14964 : run (FastGram.check) 14964 4 = true := by decide +kernel
private theorem five14968 : run (FastGram.check) 14968 4 = true := by decide +kernel
private theorem five14972 : run (FastGram.check) 14972 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 14880 14976 := by
  intro i lo hi
  rw [← FastGram.check_eq]
  exact ((join (join (join (join (sound five14880) (join (sound five14884) (sound five14888))) (join (sound five14892) (join (sound five14896) (sound five14900)))) (join (join (sound five14904) (join (sound five14908) (sound five14912))) (join (sound five14916) (join (sound five14920) (sound five14924))))) (join (join (join (sound five14928) (join (sound five14932) (sound five14936))) (join (sound five14940) (join (sound five14944) (sound five14948)))) (join (join (sound five14952) (join (sound five14956) (sound five14960))) (join (sound five14964) (join (sound five14968) (sound five14972)))))) : Span (FastGram.check) 14880 14976) i lo hi
end TuranK4Minus.ShapeChecks7.B155
