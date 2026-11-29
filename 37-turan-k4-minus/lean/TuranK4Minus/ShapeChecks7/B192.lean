import TuranK4Minus.FastGram
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B192
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five18432 : run (FastGram.check) 18432 4 = true := by decide +kernel
private theorem five18436 : run (FastGram.check) 18436 4 = true := by decide +kernel
private theorem five18440 : run (FastGram.check) 18440 4 = true := by decide +kernel
private theorem five18444 : run (FastGram.check) 18444 4 = true := by decide +kernel
private theorem five18448 : run (FastGram.check) 18448 4 = true := by decide +kernel
private theorem five18452 : run (FastGram.check) 18452 4 = true := by decide +kernel
private theorem five18456 : run (FastGram.check) 18456 4 = true := by decide +kernel
private theorem five18460 : run (FastGram.check) 18460 4 = true := by decide +kernel
private theorem five18464 : run (FastGram.check) 18464 4 = true := by decide +kernel
private theorem five18468 : run (FastGram.check) 18468 4 = true := by decide +kernel
private theorem five18472 : run (FastGram.check) 18472 4 = true := by decide +kernel
private theorem five18476 : run (FastGram.check) 18476 4 = true := by decide +kernel
private theorem five18480 : run (FastGram.check) 18480 4 = true := by decide +kernel
private theorem five18484 : run (FastGram.check) 18484 4 = true := by decide +kernel
private theorem five18488 : run (FastGram.check) 18488 4 = true := by decide +kernel
private theorem five18492 : run (FastGram.check) 18492 4 = true := by decide +kernel
private theorem five18496 : run (FastGram.check) 18496 4 = true := by decide +kernel
private theorem five18500 : run (FastGram.check) 18500 4 = true := by decide +kernel
private theorem five18504 : run (FastGram.check) 18504 4 = true := by decide +kernel
private theorem five18508 : run (FastGram.check) 18508 4 = true := by decide +kernel
private theorem five18512 : run (FastGram.check) 18512 4 = true := by decide +kernel
private theorem five18516 : run (FastGram.check) 18516 4 = true := by decide +kernel
private theorem five18520 : run (FastGram.check) 18520 4 = true := by decide +kernel
private theorem five18524 : run (FastGram.check) 18524 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 18432 18528 := by
  intro i lo hi
  rw [← FastGram.check_eq]
  exact ((join (join (join (join (sound five18432) (join (sound five18436) (sound five18440))) (join (sound five18444) (join (sound five18448) (sound five18452)))) (join (join (sound five18456) (join (sound five18460) (sound five18464))) (join (sound five18468) (join (sound five18472) (sound five18476))))) (join (join (join (sound five18480) (join (sound five18484) (sound five18488))) (join (sound five18492) (join (sound five18496) (sound five18500)))) (join (join (sound five18504) (join (sound five18508) (sound five18512))) (join (sound five18516) (join (sound five18520) (sound five18524)))))) : Span (FastGram.check) 18432 18528) i lo hi
end TuranK4Minus.ShapeChecks7.B192
