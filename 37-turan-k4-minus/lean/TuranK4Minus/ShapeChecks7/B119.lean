import TuranK4Minus.FastGram
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B119
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five11424 : run (FastGram.check) 11424 4 = true := by decide +kernel
private theorem five11428 : run (FastGram.check) 11428 4 = true := by decide +kernel
private theorem five11432 : run (FastGram.check) 11432 4 = true := by decide +kernel
private theorem five11436 : run (FastGram.check) 11436 4 = true := by decide +kernel
private theorem five11440 : run (FastGram.check) 11440 4 = true := by decide +kernel
private theorem five11444 : run (FastGram.check) 11444 4 = true := by decide +kernel
private theorem five11448 : run (FastGram.check) 11448 4 = true := by decide +kernel
private theorem five11452 : run (FastGram.check) 11452 4 = true := by decide +kernel
private theorem five11456 : run (FastGram.check) 11456 4 = true := by decide +kernel
private theorem five11460 : run (FastGram.check) 11460 4 = true := by decide +kernel
private theorem five11464 : run (FastGram.check) 11464 4 = true := by decide +kernel
private theorem five11468 : run (FastGram.check) 11468 4 = true := by decide +kernel
private theorem five11472 : run (FastGram.check) 11472 4 = true := by decide +kernel
private theorem five11476 : run (FastGram.check) 11476 4 = true := by decide +kernel
private theorem five11480 : run (FastGram.check) 11480 4 = true := by decide +kernel
private theorem five11484 : run (FastGram.check) 11484 4 = true := by decide +kernel
private theorem five11488 : run (FastGram.check) 11488 4 = true := by decide +kernel
private theorem five11492 : run (FastGram.check) 11492 4 = true := by decide +kernel
private theorem five11496 : run (FastGram.check) 11496 4 = true := by decide +kernel
private theorem five11500 : run (FastGram.check) 11500 4 = true := by decide +kernel
private theorem five11504 : run (FastGram.check) 11504 4 = true := by decide +kernel
private theorem five11508 : run (FastGram.check) 11508 4 = true := by decide +kernel
private theorem five11512 : run (FastGram.check) 11512 4 = true := by decide +kernel
private theorem five11516 : run (FastGram.check) 11516 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 11424 11520 := by
  intro i lo hi
  rw [← FastGram.check_eq]
  exact ((join (join (join (join (sound five11424) (join (sound five11428) (sound five11432))) (join (sound five11436) (join (sound five11440) (sound five11444)))) (join (join (sound five11448) (join (sound five11452) (sound five11456))) (join (sound five11460) (join (sound five11464) (sound five11468))))) (join (join (join (sound five11472) (join (sound five11476) (sound five11480))) (join (sound five11484) (join (sound five11488) (sound five11492)))) (join (join (sound five11496) (join (sound five11500) (sound five11504))) (join (sound five11508) (join (sound five11512) (sound five11516)))))) : Span (FastGram.check) 11424 11520) i lo hi
end TuranK4Minus.ShapeChecks7.B119
