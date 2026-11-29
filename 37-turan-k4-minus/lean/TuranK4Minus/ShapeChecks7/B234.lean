import TuranK4Minus.FastGram
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B234
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five22464 : run (FastGram.check) 22464 4 = true := by decide +kernel
private theorem five22468 : run (FastGram.check) 22468 4 = true := by decide +kernel
private theorem five22472 : run (FastGram.check) 22472 4 = true := by decide +kernel
private theorem five22476 : run (FastGram.check) 22476 4 = true := by decide +kernel
private theorem five22480 : run (FastGram.check) 22480 4 = true := by decide +kernel
private theorem five22484 : run (FastGram.check) 22484 4 = true := by decide +kernel
private theorem five22488 : run (FastGram.check) 22488 4 = true := by decide +kernel
private theorem five22492 : run (FastGram.check) 22492 4 = true := by decide +kernel
private theorem five22496 : run (FastGram.check) 22496 4 = true := by decide +kernel
private theorem five22500 : run (FastGram.check) 22500 4 = true := by decide +kernel
private theorem five22504 : run (FastGram.check) 22504 4 = true := by decide +kernel
private theorem five22508 : run (FastGram.check) 22508 4 = true := by decide +kernel
private theorem five22512 : run (FastGram.check) 22512 4 = true := by decide +kernel
private theorem five22516 : run (FastGram.check) 22516 4 = true := by decide +kernel
private theorem five22520 : run (FastGram.check) 22520 4 = true := by decide +kernel
private theorem five22524 : run (FastGram.check) 22524 4 = true := by decide +kernel
private theorem five22528 : run (FastGram.check) 22528 4 = true := by decide +kernel
private theorem five22532 : run (FastGram.check) 22532 4 = true := by decide +kernel
private theorem five22536 : run (FastGram.check) 22536 4 = true := by decide +kernel
private theorem five22540 : run (FastGram.check) 22540 4 = true := by decide +kernel
private theorem five22544 : run (FastGram.check) 22544 4 = true := by decide +kernel
private theorem five22548 : run (FastGram.check) 22548 4 = true := by decide +kernel
private theorem five22552 : run (FastGram.check) 22552 4 = true := by decide +kernel
private theorem five22556 : run (FastGram.check) 22556 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 22464 22560 := by
  intro i lo hi
  rw [← FastGram.check_eq]
  exact ((join (join (join (join (sound five22464) (join (sound five22468) (sound five22472))) (join (sound five22476) (join (sound five22480) (sound five22484)))) (join (join (sound five22488) (join (sound five22492) (sound five22496))) (join (sound five22500) (join (sound five22504) (sound five22508))))) (join (join (join (sound five22512) (join (sound five22516) (sound five22520))) (join (sound five22524) (join (sound five22528) (sound five22532)))) (join (join (sound five22536) (join (sound five22540) (sound five22544))) (join (sound five22548) (join (sound five22552) (sound five22556)))))) : Span (FastGram.check) 22464 22560) i lo hi
end TuranK4Minus.ShapeChecks7.B234
