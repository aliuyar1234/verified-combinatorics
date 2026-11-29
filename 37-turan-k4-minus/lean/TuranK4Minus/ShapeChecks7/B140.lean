import TuranK4Minus.FastGram
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B140
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five13440 : run (FastGram.check) 13440 4 = true := by decide +kernel
private theorem five13444 : run (FastGram.check) 13444 4 = true := by decide +kernel
private theorem five13448 : run (FastGram.check) 13448 4 = true := by decide +kernel
private theorem five13452 : run (FastGram.check) 13452 4 = true := by decide +kernel
private theorem five13456 : run (FastGram.check) 13456 4 = true := by decide +kernel
private theorem five13460 : run (FastGram.check) 13460 4 = true := by decide +kernel
private theorem five13464 : run (FastGram.check) 13464 4 = true := by decide +kernel
private theorem five13468 : run (FastGram.check) 13468 4 = true := by decide +kernel
private theorem five13472 : run (FastGram.check) 13472 4 = true := by decide +kernel
private theorem five13476 : run (FastGram.check) 13476 4 = true := by decide +kernel
private theorem five13480 : run (FastGram.check) 13480 4 = true := by decide +kernel
private theorem five13484 : run (FastGram.check) 13484 4 = true := by decide +kernel
private theorem five13488 : run (FastGram.check) 13488 4 = true := by decide +kernel
private theorem five13492 : run (FastGram.check) 13492 4 = true := by decide +kernel
private theorem five13496 : run (FastGram.check) 13496 4 = true := by decide +kernel
private theorem five13500 : run (FastGram.check) 13500 4 = true := by decide +kernel
private theorem five13504 : run (FastGram.check) 13504 4 = true := by decide +kernel
private theorem five13508 : run (FastGram.check) 13508 4 = true := by decide +kernel
private theorem five13512 : run (FastGram.check) 13512 4 = true := by decide +kernel
private theorem five13516 : run (FastGram.check) 13516 4 = true := by decide +kernel
private theorem five13520 : run (FastGram.check) 13520 4 = true := by decide +kernel
private theorem five13524 : run (FastGram.check) 13524 4 = true := by decide +kernel
private theorem five13528 : run (FastGram.check) 13528 4 = true := by decide +kernel
private theorem five13532 : run (FastGram.check) 13532 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 13440 13536 := by
  intro i lo hi
  rw [← FastGram.check_eq]
  exact ((join (join (join (join (sound five13440) (join (sound five13444) (sound five13448))) (join (sound five13452) (join (sound five13456) (sound five13460)))) (join (join (sound five13464) (join (sound five13468) (sound five13472))) (join (sound five13476) (join (sound five13480) (sound five13484))))) (join (join (join (sound five13488) (join (sound five13492) (sound five13496))) (join (sound five13500) (join (sound five13504) (sound five13508)))) (join (join (sound five13512) (join (sound five13516) (sound five13520))) (join (sound five13524) (join (sound five13528) (sound five13532)))))) : Span (FastGram.check) 13440 13536) i lo hi
end TuranK4Minus.ShapeChecks7.B140
