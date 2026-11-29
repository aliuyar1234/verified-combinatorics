import TuranK4Minus.FastFive
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B52
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five4992 : run (FastFive.check .five) 4992 4 = true := by decide +kernel
private theorem five4996 : run (FastFive.check .five) 4996 4 = true := by decide +kernel
private theorem five5000 : run (FastFive.check .five) 5000 4 = true := by decide +kernel
private theorem five5004 : run (FastFive.check .five) 5004 4 = true := by decide +kernel
private theorem five5008 : run (FastFive.check .five) 5008 4 = true := by decide +kernel
private theorem five5012 : run (FastFive.check .five) 5012 4 = true := by decide +kernel
private theorem five5016 : run (FastFive.check .five) 5016 4 = true := by decide +kernel
private theorem five5020 : run (FastFive.check .five) 5020 4 = true := by decide +kernel
private theorem five5024 : run (FastFive.check .five) 5024 4 = true := by decide +kernel
private theorem five5028 : run (FastFive.check .five) 5028 4 = true := by decide +kernel
private theorem five5032 : run (FastFive.check .five) 5032 4 = true := by decide +kernel
private theorem five5036 : run (FastFive.check .five) 5036 4 = true := by decide +kernel
private theorem five5040 : run (FastFive.check .five) 5040 4 = true := by decide +kernel
private theorem five5044 : run (FastFive.check .five) 5044 4 = true := by decide +kernel
private theorem five5048 : run (FastFive.check .five) 5048 4 = true := by decide +kernel
private theorem five5052 : run (FastFive.check .five) 5052 4 = true := by decide +kernel
private theorem five5056 : run (FastFive.check .five) 5056 4 = true := by decide +kernel
private theorem five5060 : run (FastFive.check .five) 5060 4 = true := by decide +kernel
private theorem five5064 : run (FastFive.check .five) 5064 4 = true := by decide +kernel
private theorem five5068 : run (FastFive.check .five) 5068 4 = true := by decide +kernel
private theorem five5072 : run (FastFive.check .five) 5072 4 = true := by decide +kernel
private theorem five5076 : run (FastFive.check .five) 5076 4 = true := by decide +kernel
private theorem five5080 : run (FastFive.check .five) 5080 4 = true := by decide +kernel
private theorem five5084 : run (FastFive.check .five) 5084 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 4992 5088 := by
  intro i lo hi
  rw [← FastFive.check_eq]
  exact ((join (join (join (join (sound five4992) (join (sound five4996) (sound five5000))) (join (sound five5004) (join (sound five5008) (sound five5012)))) (join (join (sound five5016) (join (sound five5020) (sound five5024))) (join (sound five5028) (join (sound five5032) (sound five5036))))) (join (join (join (sound five5040) (join (sound five5044) (sound five5048))) (join (sound five5052) (join (sound five5056) (sound five5060)))) (join (join (sound five5064) (join (sound five5068) (sound five5072))) (join (sound five5076) (join (sound five5080) (sound five5084)))))) : Span (FastFive.check .five) 4992 5088) i lo hi
end TuranK4Minus.ShapeChecks7.B52
