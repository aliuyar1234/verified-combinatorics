import TuranK4Minus.FastGram
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B228
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five21888 : run (FastGram.check) 21888 4 = true := by decide +kernel
private theorem five21892 : run (FastGram.check) 21892 4 = true := by decide +kernel
private theorem five21896 : run (FastGram.check) 21896 4 = true := by decide +kernel
private theorem five21900 : run (FastGram.check) 21900 4 = true := by decide +kernel
private theorem five21904 : run (FastGram.check) 21904 4 = true := by decide +kernel
private theorem five21908 : run (FastGram.check) 21908 4 = true := by decide +kernel
private theorem five21912 : run (FastGram.check) 21912 4 = true := by decide +kernel
private theorem five21916 : run (FastGram.check) 21916 4 = true := by decide +kernel
private theorem five21920 : run (FastGram.check) 21920 4 = true := by decide +kernel
private theorem five21924 : run (FastGram.check) 21924 4 = true := by decide +kernel
private theorem five21928 : run (FastGram.check) 21928 4 = true := by decide +kernel
private theorem five21932 : run (FastGram.check) 21932 4 = true := by decide +kernel
private theorem five21936 : run (FastGram.check) 21936 4 = true := by decide +kernel
private theorem five21940 : run (FastGram.check) 21940 4 = true := by decide +kernel
private theorem five21944 : run (FastGram.check) 21944 4 = true := by decide +kernel
private theorem five21948 : run (FastGram.check) 21948 4 = true := by decide +kernel
private theorem five21952 : run (FastGram.check) 21952 4 = true := by decide +kernel
private theorem five21956 : run (FastGram.check) 21956 4 = true := by decide +kernel
private theorem five21960 : run (FastGram.check) 21960 4 = true := by decide +kernel
private theorem five21964 : run (FastGram.check) 21964 4 = true := by decide +kernel
private theorem five21968 : run (FastGram.check) 21968 4 = true := by decide +kernel
private theorem five21972 : run (FastGram.check) 21972 4 = true := by decide +kernel
private theorem five21976 : run (FastGram.check) 21976 4 = true := by decide +kernel
private theorem five21980 : run (FastGram.check) 21980 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 21888 21984 := by
  intro i lo hi
  rw [← FastGram.check_eq]
  exact ((join (join (join (join (sound five21888) (join (sound five21892) (sound five21896))) (join (sound five21900) (join (sound five21904) (sound five21908)))) (join (join (sound five21912) (join (sound five21916) (sound five21920))) (join (sound five21924) (join (sound five21928) (sound five21932))))) (join (join (join (sound five21936) (join (sound five21940) (sound five21944))) (join (sound five21948) (join (sound five21952) (sound five21956)))) (join (join (sound five21960) (join (sound five21964) (sound five21968))) (join (sound five21972) (join (sound five21976) (sound five21980)))))) : Span (FastGram.check) 21888 21984) i lo hi
end TuranK4Minus.ShapeChecks7.B228
