import TuranK4Minus.FastGram
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B166
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five15936 : run (FastGram.check) 15936 4 = true := by decide +kernel
private theorem five15940 : run (FastGram.check) 15940 4 = true := by decide +kernel
private theorem five15944 : run (FastGram.check) 15944 4 = true := by decide +kernel
private theorem five15948 : run (FastGram.check) 15948 4 = true := by decide +kernel
private theorem five15952 : run (FastGram.check) 15952 4 = true := by decide +kernel
private theorem five15956 : run (FastGram.check) 15956 4 = true := by decide +kernel
private theorem five15960 : run (FastGram.check) 15960 4 = true := by decide +kernel
private theorem five15964 : run (FastGram.check) 15964 4 = true := by decide +kernel
private theorem five15968 : run (FastGram.check) 15968 4 = true := by decide +kernel
private theorem five15972 : run (FastGram.check) 15972 4 = true := by decide +kernel
private theorem five15976 : run (FastGram.check) 15976 4 = true := by decide +kernel
private theorem five15980 : run (FastGram.check) 15980 4 = true := by decide +kernel
private theorem five15984 : run (FastGram.check) 15984 4 = true := by decide +kernel
private theorem five15988 : run (FastGram.check) 15988 4 = true := by decide +kernel
private theorem five15992 : run (FastGram.check) 15992 4 = true := by decide +kernel
private theorem five15996 : run (FastGram.check) 15996 4 = true := by decide +kernel
private theorem five16000 : run (FastGram.check) 16000 4 = true := by decide +kernel
private theorem five16004 : run (FastGram.check) 16004 4 = true := by decide +kernel
private theorem five16008 : run (FastGram.check) 16008 4 = true := by decide +kernel
private theorem five16012 : run (FastGram.check) 16012 4 = true := by decide +kernel
private theorem five16016 : run (FastGram.check) 16016 4 = true := by decide +kernel
private theorem five16020 : run (FastGram.check) 16020 4 = true := by decide +kernel
private theorem five16024 : run (FastGram.check) 16024 4 = true := by decide +kernel
private theorem five16028 : run (FastGram.check) 16028 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 15936 16032 := by
  intro i lo hi
  rw [← FastGram.check_eq]
  exact ((join (join (join (join (sound five15936) (join (sound five15940) (sound five15944))) (join (sound five15948) (join (sound five15952) (sound five15956)))) (join (join (sound five15960) (join (sound five15964) (sound five15968))) (join (sound five15972) (join (sound five15976) (sound five15980))))) (join (join (join (sound five15984) (join (sound five15988) (sound five15992))) (join (sound five15996) (join (sound five16000) (sound five16004)))) (join (join (sound five16008) (join (sound five16012) (sound five16016))) (join (sound five16020) (join (sound five16024) (sound five16028)))))) : Span (FastGram.check) 15936 16032) i lo hi
end TuranK4Minus.ShapeChecks7.B166
