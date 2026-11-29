import TuranK4Minus.FastFive
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B56
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five5376 : run (FastFive.check .five) 5376 4 = true := by decide +kernel
private theorem five5380 : run (FastFive.check .five) 5380 4 = true := by decide +kernel
private theorem five5384 : run (FastFive.check .five) 5384 4 = true := by decide +kernel
private theorem five5388 : run (FastFive.check .five) 5388 4 = true := by decide +kernel
private theorem five5392 : run (FastFive.check .five) 5392 4 = true := by decide +kernel
private theorem five5396 : run (FastFive.check .five) 5396 4 = true := by decide +kernel
private theorem five5400 : run (FastFive.check .five) 5400 4 = true := by decide +kernel
private theorem five5404 : run (FastFive.check .five) 5404 4 = true := by decide +kernel
private theorem five5408 : run (FastFive.check .five) 5408 4 = true := by decide +kernel
private theorem five5412 : run (FastFive.check .five) 5412 4 = true := by decide +kernel
private theorem five5416 : run (FastFive.check .five) 5416 4 = true := by decide +kernel
private theorem five5420 : run (FastFive.check .five) 5420 4 = true := by decide +kernel
private theorem five5424 : run (FastFive.check .five) 5424 4 = true := by decide +kernel
private theorem five5428 : run (FastFive.check .five) 5428 4 = true := by decide +kernel
private theorem five5432 : run (FastFive.check .five) 5432 4 = true := by decide +kernel
private theorem five5436 : run (FastFive.check .five) 5436 4 = true := by decide +kernel
private theorem five5440 : run (FastFive.check .five) 5440 4 = true := by decide +kernel
private theorem five5444 : run (FastFive.check .five) 5444 4 = true := by decide +kernel
private theorem five5448 : run (FastFive.check .five) 5448 4 = true := by decide +kernel
private theorem five5452 : run (FastFive.check .five) 5452 4 = true := by decide +kernel
private theorem five5456 : run (FastFive.check .five) 5456 4 = true := by decide +kernel
private theorem five5460 : run (FastFive.check .five) 5460 4 = true := by decide +kernel
private theorem five5464 : run (FastFive.check .five) 5464 4 = true := by decide +kernel
private theorem five5468 : run (FastFive.check .five) 5468 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 5376 5472 := by
  intro i lo hi
  rw [← FastFive.check_eq]
  exact ((join (join (join (join (sound five5376) (join (sound five5380) (sound five5384))) (join (sound five5388) (join (sound five5392) (sound five5396)))) (join (join (sound five5400) (join (sound five5404) (sound five5408))) (join (sound five5412) (join (sound five5416) (sound five5420))))) (join (join (join (sound five5424) (join (sound five5428) (sound five5432))) (join (sound five5436) (join (sound five5440) (sound five5444)))) (join (join (sound five5448) (join (sound five5452) (sound five5456))) (join (sound five5460) (join (sound five5464) (sound five5468)))))) : Span (FastFive.check .five) 5376 5472) i lo hi
end TuranK4Minus.ShapeChecks7.B56
