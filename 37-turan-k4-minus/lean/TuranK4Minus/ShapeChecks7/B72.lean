import TuranK4Minus.FastFive
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B72
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five6912 : run (FastFive.check .five) 6912 4 = true := by decide +kernel
private theorem five6916 : run (FastFive.check .five) 6916 4 = true := by decide +kernel
private theorem five6920 : run (FastFive.check .five) 6920 4 = true := by decide +kernel
private theorem five6924 : run (FastFive.check .five) 6924 4 = true := by decide +kernel
private theorem five6928 : run (FastFive.check .five) 6928 4 = true := by decide +kernel
private theorem five6932 : run (FastFive.check .five) 6932 4 = true := by decide +kernel
private theorem five6936 : run (FastFive.check .five) 6936 4 = true := by decide +kernel
private theorem five6940 : run (FastFive.check .five) 6940 4 = true := by decide +kernel
private theorem five6944 : run (FastFive.check .five) 6944 4 = true := by decide +kernel
private theorem five6948 : run (FastFive.check .five) 6948 4 = true := by decide +kernel
private theorem five6952 : run (FastFive.check .five) 6952 4 = true := by decide +kernel
private theorem five6956 : run (FastFive.check .five) 6956 4 = true := by decide +kernel
private theorem five6960 : run (FastFive.check .five) 6960 4 = true := by decide +kernel
private theorem five6964 : run (FastFive.check .five) 6964 4 = true := by decide +kernel
private theorem five6968 : run (FastFive.check .five) 6968 4 = true := by decide +kernel
private theorem five6972 : run (FastFive.check .five) 6972 4 = true := by decide +kernel
private theorem five6976 : run (FastFive.check .five) 6976 4 = true := by decide +kernel
private theorem five6980 : run (FastFive.check .five) 6980 4 = true := by decide +kernel
private theorem five6984 : run (FastFive.check .five) 6984 4 = true := by decide +kernel
private theorem five6988 : run (FastFive.check .five) 6988 4 = true := by decide +kernel
private theorem five6992 : run (FastFive.check .five) 6992 4 = true := by decide +kernel
private theorem five6996 : run (FastFive.check .five) 6996 4 = true := by decide +kernel
private theorem five7000 : run (FastFive.check .five) 7000 4 = true := by decide +kernel
private theorem five7004 : run (FastFive.check .five) 7004 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 6912 7008 := by
  intro i lo hi
  rw [← FastFive.check_eq]
  exact ((join (join (join (join (sound five6912) (join (sound five6916) (sound five6920))) (join (sound five6924) (join (sound five6928) (sound five6932)))) (join (join (sound five6936) (join (sound five6940) (sound five6944))) (join (sound five6948) (join (sound five6952) (sound five6956))))) (join (join (join (sound five6960) (join (sound five6964) (sound five6968))) (join (sound five6972) (join (sound five6976) (sound five6980)))) (join (join (sound five6984) (join (sound five6988) (sound five6992))) (join (sound five6996) (join (sound five7000) (sound five7004)))))) : Span (FastFive.check .five) 6912 7008) i lo hi
end TuranK4Minus.ShapeChecks7.B72
