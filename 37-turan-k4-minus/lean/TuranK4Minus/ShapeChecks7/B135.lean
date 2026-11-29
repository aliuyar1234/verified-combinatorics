import TuranK4Minus.FastGram
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B135
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five12960 : run (FastGram.check) 12960 4 = true := by decide +kernel
private theorem five12964 : run (FastGram.check) 12964 4 = true := by decide +kernel
private theorem five12968 : run (FastGram.check) 12968 4 = true := by decide +kernel
private theorem five12972 : run (FastGram.check) 12972 4 = true := by decide +kernel
private theorem five12976 : run (FastGram.check) 12976 4 = true := by decide +kernel
private theorem five12980 : run (FastGram.check) 12980 4 = true := by decide +kernel
private theorem five12984 : run (FastGram.check) 12984 4 = true := by decide +kernel
private theorem five12988 : run (FastGram.check) 12988 4 = true := by decide +kernel
private theorem five12992 : run (FastGram.check) 12992 4 = true := by decide +kernel
private theorem five12996 : run (FastGram.check) 12996 4 = true := by decide +kernel
private theorem five13000 : run (FastGram.check) 13000 4 = true := by decide +kernel
private theorem five13004 : run (FastGram.check) 13004 4 = true := by decide +kernel
private theorem five13008 : run (FastGram.check) 13008 4 = true := by decide +kernel
private theorem five13012 : run (FastGram.check) 13012 4 = true := by decide +kernel
private theorem five13016 : run (FastGram.check) 13016 4 = true := by decide +kernel
private theorem five13020 : run (FastGram.check) 13020 4 = true := by decide +kernel
private theorem five13024 : run (FastGram.check) 13024 4 = true := by decide +kernel
private theorem five13028 : run (FastGram.check) 13028 4 = true := by decide +kernel
private theorem five13032 : run (FastGram.check) 13032 4 = true := by decide +kernel
private theorem five13036 : run (FastGram.check) 13036 4 = true := by decide +kernel
private theorem five13040 : run (FastGram.check) 13040 4 = true := by decide +kernel
private theorem five13044 : run (FastGram.check) 13044 4 = true := by decide +kernel
private theorem five13048 : run (FastGram.check) 13048 4 = true := by decide +kernel
private theorem five13052 : run (FastGram.check) 13052 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 12960 13056 := by
  intro i lo hi
  rw [← FastGram.check_eq]
  exact ((join (join (join (join (sound five12960) (join (sound five12964) (sound five12968))) (join (sound five12972) (join (sound five12976) (sound five12980)))) (join (join (sound five12984) (join (sound five12988) (sound five12992))) (join (sound five12996) (join (sound five13000) (sound five13004))))) (join (join (join (sound five13008) (join (sound five13012) (sound five13016))) (join (sound five13020) (join (sound five13024) (sound five13028)))) (join (join (sound five13032) (join (sound five13036) (sound five13040))) (join (sound five13044) (join (sound five13048) (sound five13052)))))) : Span (FastGram.check) 12960 13056) i lo hi
end TuranK4Minus.ShapeChecks7.B135
