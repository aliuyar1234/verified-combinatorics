import TuranK4Minus.FastGram
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B161
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five15456 : run (FastGram.check) 15456 4 = true := by decide +kernel
private theorem five15460 : run (FastGram.check) 15460 4 = true := by decide +kernel
private theorem five15464 : run (FastGram.check) 15464 4 = true := by decide +kernel
private theorem five15468 : run (FastGram.check) 15468 4 = true := by decide +kernel
private theorem five15472 : run (FastGram.check) 15472 4 = true := by decide +kernel
private theorem five15476 : run (FastGram.check) 15476 4 = true := by decide +kernel
private theorem five15480 : run (FastGram.check) 15480 4 = true := by decide +kernel
private theorem five15484 : run (FastGram.check) 15484 4 = true := by decide +kernel
private theorem five15488 : run (FastGram.check) 15488 4 = true := by decide +kernel
private theorem five15492 : run (FastGram.check) 15492 4 = true := by decide +kernel
private theorem five15496 : run (FastGram.check) 15496 4 = true := by decide +kernel
private theorem five15500 : run (FastGram.check) 15500 4 = true := by decide +kernel
private theorem five15504 : run (FastGram.check) 15504 4 = true := by decide +kernel
private theorem five15508 : run (FastGram.check) 15508 4 = true := by decide +kernel
private theorem five15512 : run (FastGram.check) 15512 4 = true := by decide +kernel
private theorem five15516 : run (FastGram.check) 15516 4 = true := by decide +kernel
private theorem five15520 : run (FastGram.check) 15520 4 = true := by decide +kernel
private theorem five15524 : run (FastGram.check) 15524 4 = true := by decide +kernel
private theorem five15528 : run (FastGram.check) 15528 4 = true := by decide +kernel
private theorem five15532 : run (FastGram.check) 15532 4 = true := by decide +kernel
private theorem five15536 : run (FastGram.check) 15536 4 = true := by decide +kernel
private theorem five15540 : run (FastGram.check) 15540 4 = true := by decide +kernel
private theorem five15544 : run (FastGram.check) 15544 4 = true := by decide +kernel
private theorem five15548 : run (FastGram.check) 15548 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 15456 15552 := by
  intro i lo hi
  rw [← FastGram.check_eq]
  exact ((join (join (join (join (sound five15456) (join (sound five15460) (sound five15464))) (join (sound five15468) (join (sound five15472) (sound five15476)))) (join (join (sound five15480) (join (sound five15484) (sound five15488))) (join (sound five15492) (join (sound five15496) (sound five15500))))) (join (join (join (sound five15504) (join (sound five15508) (sound five15512))) (join (sound five15516) (join (sound five15520) (sound five15524)))) (join (join (sound five15528) (join (sound five15532) (sound five15536))) (join (sound five15540) (join (sound five15544) (sound five15548)))))) : Span (FastGram.check) 15456 15552) i lo hi
end TuranK4Minus.ShapeChecks7.B161
