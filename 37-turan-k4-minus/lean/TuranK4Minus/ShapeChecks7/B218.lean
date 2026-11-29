import TuranK4Minus.FastGram
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B218
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five20928 : run (FastGram.check) 20928 4 = true := by decide +kernel
private theorem five20932 : run (FastGram.check) 20932 4 = true := by decide +kernel
private theorem five20936 : run (FastGram.check) 20936 4 = true := by decide +kernel
private theorem five20940 : run (FastGram.check) 20940 4 = true := by decide +kernel
private theorem five20944 : run (FastGram.check) 20944 4 = true := by decide +kernel
private theorem five20948 : run (FastGram.check) 20948 4 = true := by decide +kernel
private theorem five20952 : run (FastGram.check) 20952 4 = true := by decide +kernel
private theorem five20956 : run (FastGram.check) 20956 4 = true := by decide +kernel
private theorem five20960 : run (FastGram.check) 20960 4 = true := by decide +kernel
private theorem five20964 : run (FastGram.check) 20964 4 = true := by decide +kernel
private theorem five20968 : run (FastGram.check) 20968 4 = true := by decide +kernel
private theorem five20972 : run (FastGram.check) 20972 4 = true := by decide +kernel
private theorem five20976 : run (FastGram.check) 20976 4 = true := by decide +kernel
private theorem five20980 : run (FastGram.check) 20980 4 = true := by decide +kernel
private theorem five20984 : run (FastGram.check) 20984 4 = true := by decide +kernel
private theorem five20988 : run (FastGram.check) 20988 4 = true := by decide +kernel
private theorem five20992 : run (FastGram.check) 20992 4 = true := by decide +kernel
private theorem five20996 : run (FastGram.check) 20996 4 = true := by decide +kernel
private theorem five21000 : run (FastGram.check) 21000 4 = true := by decide +kernel
private theorem five21004 : run (FastGram.check) 21004 4 = true := by decide +kernel
private theorem five21008 : run (FastGram.check) 21008 4 = true := by decide +kernel
private theorem five21012 : run (FastGram.check) 21012 4 = true := by decide +kernel
private theorem five21016 : run (FastGram.check) 21016 4 = true := by decide +kernel
private theorem five21020 : run (FastGram.check) 21020 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 20928 21024 := by
  intro i lo hi
  rw [← FastGram.check_eq]
  exact ((join (join (join (join (sound five20928) (join (sound five20932) (sound five20936))) (join (sound five20940) (join (sound five20944) (sound five20948)))) (join (join (sound five20952) (join (sound five20956) (sound five20960))) (join (sound five20964) (join (sound five20968) (sound five20972))))) (join (join (join (sound five20976) (join (sound five20980) (sound five20984))) (join (sound five20988) (join (sound five20992) (sound five20996)))) (join (join (sound five21000) (join (sound five21004) (sound five21008))) (join (sound five21012) (join (sound five21016) (sound five21020)))))) : Span (FastGram.check) 20928 21024) i lo hi
end TuranK4Minus.ShapeChecks7.B218
