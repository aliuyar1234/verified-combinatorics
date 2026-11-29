import TuranK4Minus.FastFive
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B77
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five7392 : run (FastFive.check .five) 7392 4 = true := by decide +kernel
private theorem five7396 : run (FastFive.check .five) 7396 4 = true := by decide +kernel
private theorem five7400 : run (FastFive.check .five) 7400 4 = true := by decide +kernel
private theorem five7404 : run (FastFive.check .five) 7404 4 = true := by decide +kernel
private theorem five7408 : run (FastFive.check .five) 7408 4 = true := by decide +kernel
private theorem five7412 : run (FastFive.check .five) 7412 4 = true := by decide +kernel
private theorem five7416 : run (FastFive.check .five) 7416 4 = true := by decide +kernel
private theorem five7420 : run (FastFive.check .five) 7420 4 = true := by decide +kernel
private theorem five7424 : run (FastFive.check .five) 7424 4 = true := by decide +kernel
private theorem five7428 : run (FastFive.check .five) 7428 4 = true := by decide +kernel
private theorem five7432 : run (FastFive.check .five) 7432 4 = true := by decide +kernel
private theorem five7436 : run (FastFive.check .five) 7436 4 = true := by decide +kernel
private theorem five7440 : run (FastFive.check .five) 7440 4 = true := by decide +kernel
private theorem five7444 : run (FastFive.check .five) 7444 4 = true := by decide +kernel
private theorem five7448 : run (FastFive.check .five) 7448 4 = true := by decide +kernel
private theorem five7452 : run (FastFive.check .five) 7452 4 = true := by decide +kernel
private theorem five7456 : run (FastFive.check .five) 7456 4 = true := by decide +kernel
private theorem five7460 : run (FastFive.check .five) 7460 4 = true := by decide +kernel
private theorem five7464 : run (FastFive.check .five) 7464 4 = true := by decide +kernel
private theorem five7468 : run (FastFive.check .five) 7468 4 = true := by decide +kernel
private theorem five7472 : run (FastFive.check .five) 7472 4 = true := by decide +kernel
private theorem five7476 : run (FastFive.check .five) 7476 4 = true := by decide +kernel
private theorem five7480 : run (FastFive.check .five) 7480 4 = true := by decide +kernel
private theorem five7484 : run (FastFive.check .five) 7484 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 7392 7488 := by
  intro i lo hi
  rw [← FastFive.check_eq]
  exact ((join (join (join (join (sound five7392) (join (sound five7396) (sound five7400))) (join (sound five7404) (join (sound five7408) (sound five7412)))) (join (join (sound five7416) (join (sound five7420) (sound five7424))) (join (sound five7428) (join (sound five7432) (sound five7436))))) (join (join (join (sound five7440) (join (sound five7444) (sound five7448))) (join (sound five7452) (join (sound five7456) (sound five7460)))) (join (join (sound five7464) (join (sound five7468) (sound five7472))) (join (sound five7476) (join (sound five7480) (sound five7484)))))) : Span (FastFive.check .five) 7392 7488) i lo hi
end TuranK4Minus.ShapeChecks7.B77
