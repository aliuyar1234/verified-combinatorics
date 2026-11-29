import TuranK4Minus.FastGram
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B223
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five21408 : run (FastGram.check) 21408 4 = true := by decide +kernel
private theorem five21412 : run (FastGram.check) 21412 4 = true := by decide +kernel
private theorem five21416 : run (FastGram.check) 21416 4 = true := by decide +kernel
private theorem five21420 : run (FastGram.check) 21420 4 = true := by decide +kernel
private theorem five21424 : run (FastGram.check) 21424 4 = true := by decide +kernel
private theorem five21428 : run (FastGram.check) 21428 4 = true := by decide +kernel
private theorem five21432 : run (FastGram.check) 21432 4 = true := by decide +kernel
private theorem five21436 : run (FastGram.check) 21436 4 = true := by decide +kernel
private theorem five21440 : run (FastGram.check) 21440 4 = true := by decide +kernel
private theorem five21444 : run (FastGram.check) 21444 4 = true := by decide +kernel
private theorem five21448 : run (FastGram.check) 21448 4 = true := by decide +kernel
private theorem five21452 : run (FastGram.check) 21452 4 = true := by decide +kernel
private theorem five21456 : run (FastGram.check) 21456 4 = true := by decide +kernel
private theorem five21460 : run (FastGram.check) 21460 4 = true := by decide +kernel
private theorem five21464 : run (FastGram.check) 21464 4 = true := by decide +kernel
private theorem five21468 : run (FastGram.check) 21468 4 = true := by decide +kernel
private theorem five21472 : run (FastGram.check) 21472 4 = true := by decide +kernel
private theorem five21476 : run (FastGram.check) 21476 4 = true := by decide +kernel
private theorem five21480 : run (FastGram.check) 21480 4 = true := by decide +kernel
private theorem five21484 : run (FastGram.check) 21484 4 = true := by decide +kernel
private theorem five21488 : run (FastGram.check) 21488 4 = true := by decide +kernel
private theorem five21492 : run (FastGram.check) 21492 4 = true := by decide +kernel
private theorem five21496 : run (FastGram.check) 21496 4 = true := by decide +kernel
private theorem five21500 : run (FastGram.check) 21500 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 21408 21504 := by
  intro i lo hi
  rw [← FastGram.check_eq]
  exact ((join (join (join (join (sound five21408) (join (sound five21412) (sound five21416))) (join (sound five21420) (join (sound five21424) (sound five21428)))) (join (join (sound five21432) (join (sound five21436) (sound five21440))) (join (sound five21444) (join (sound five21448) (sound five21452))))) (join (join (join (sound five21456) (join (sound five21460) (sound five21464))) (join (sound five21468) (join (sound five21472) (sound five21476)))) (join (join (sound five21480) (join (sound five21484) (sound five21488))) (join (sound five21492) (join (sound five21496) (sound five21500)))))) : Span (FastGram.check) 21408 21504) i lo hi
end TuranK4Minus.ShapeChecks7.B223
