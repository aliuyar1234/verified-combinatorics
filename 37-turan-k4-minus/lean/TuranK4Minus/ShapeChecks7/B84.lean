import TuranK4Minus.FastFive
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B84
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five8064 : run (FastFive.check .five) 8064 4 = true := by decide +kernel
private theorem five8068 : run (FastFive.check .five) 8068 4 = true := by decide +kernel
private theorem five8072 : run (FastFive.check .five) 8072 4 = true := by decide +kernel
private theorem five8076 : run (FastFive.check .five) 8076 4 = true := by decide +kernel
private theorem five8080 : run (FastFive.check .five) 8080 4 = true := by decide +kernel
private theorem five8084 : run (FastFive.check .five) 8084 4 = true := by decide +kernel
private theorem five8088 : run (FastFive.check .five) 8088 4 = true := by decide +kernel
private theorem five8092 : run (FastFive.check .five) 8092 4 = true := by decide +kernel
private theorem five8096 : run (FastFive.check .five) 8096 4 = true := by decide +kernel
private theorem five8100 : run (FastFive.check .five) 8100 4 = true := by decide +kernel
private theorem five8104 : run (FastFive.check .five) 8104 4 = true := by decide +kernel
private theorem five8108 : run (FastFive.check .five) 8108 4 = true := by decide +kernel
private theorem five8112 : run (FastFive.check .five) 8112 4 = true := by decide +kernel
private theorem five8116 : run (FastFive.check .five) 8116 4 = true := by decide +kernel
private theorem five8120 : run (FastFive.check .five) 8120 4 = true := by decide +kernel
private theorem five8124 : run (FastFive.check .five) 8124 4 = true := by decide +kernel
private theorem five8128 : run (FastFive.check .five) 8128 4 = true := by decide +kernel
private theorem five8132 : run (FastFive.check .five) 8132 4 = true := by decide +kernel
private theorem five8136 : run (FastFive.check .five) 8136 4 = true := by decide +kernel
private theorem five8140 : run (FastFive.check .five) 8140 4 = true := by decide +kernel
private theorem five8144 : run (FastFive.check .five) 8144 4 = true := by decide +kernel
private theorem five8148 : run (FastFive.check .five) 8148 4 = true := by decide +kernel
private theorem five8152 : run (FastFive.check .five) 8152 4 = true := by decide +kernel
private theorem five8156 : run (FastFive.check .five) 8156 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 8064 8160 := by
  intro i lo hi
  rw [← FastFive.check_eq]
  exact ((join (join (join (join (sound five8064) (join (sound five8068) (sound five8072))) (join (sound five8076) (join (sound five8080) (sound five8084)))) (join (join (sound five8088) (join (sound five8092) (sound five8096))) (join (sound five8100) (join (sound five8104) (sound five8108))))) (join (join (join (sound five8112) (join (sound five8116) (sound five8120))) (join (sound five8124) (join (sound five8128) (sound five8132)))) (join (join (sound five8136) (join (sound five8140) (sound five8144))) (join (sound five8148) (join (sound five8152) (sound five8156)))))) : Span (FastFive.check .five) 8064 8160) i lo hi
end TuranK4Minus.ShapeChecks7.B84
