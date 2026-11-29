import TuranK4Minus.FastGram
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B151
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five14496 : run (FastGram.check) 14496 4 = true := by decide +kernel
private theorem five14500 : run (FastGram.check) 14500 4 = true := by decide +kernel
private theorem five14504 : run (FastGram.check) 14504 4 = true := by decide +kernel
private theorem five14508 : run (FastGram.check) 14508 4 = true := by decide +kernel
private theorem five14512 : run (FastGram.check) 14512 4 = true := by decide +kernel
private theorem five14516 : run (FastGram.check) 14516 4 = true := by decide +kernel
private theorem five14520 : run (FastGram.check) 14520 4 = true := by decide +kernel
private theorem five14524 : run (FastGram.check) 14524 4 = true := by decide +kernel
private theorem five14528 : run (FastGram.check) 14528 4 = true := by decide +kernel
private theorem five14532 : run (FastGram.check) 14532 4 = true := by decide +kernel
private theorem five14536 : run (FastGram.check) 14536 4 = true := by decide +kernel
private theorem five14540 : run (FastGram.check) 14540 4 = true := by decide +kernel
private theorem five14544 : run (FastGram.check) 14544 4 = true := by decide +kernel
private theorem five14548 : run (FastGram.check) 14548 4 = true := by decide +kernel
private theorem five14552 : run (FastGram.check) 14552 4 = true := by decide +kernel
private theorem five14556 : run (FastGram.check) 14556 4 = true := by decide +kernel
private theorem five14560 : run (FastGram.check) 14560 4 = true := by decide +kernel
private theorem five14564 : run (FastGram.check) 14564 4 = true := by decide +kernel
private theorem five14568 : run (FastGram.check) 14568 4 = true := by decide +kernel
private theorem five14572 : run (FastGram.check) 14572 4 = true := by decide +kernel
private theorem five14576 : run (FastGram.check) 14576 4 = true := by decide +kernel
private theorem five14580 : run (FastGram.check) 14580 4 = true := by decide +kernel
private theorem five14584 : run (FastGram.check) 14584 4 = true := by decide +kernel
private theorem five14588 : run (FastGram.check) 14588 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 14496 14592 := by
  intro i lo hi
  rw [← FastGram.check_eq]
  exact ((join (join (join (join (sound five14496) (join (sound five14500) (sound five14504))) (join (sound five14508) (join (sound five14512) (sound five14516)))) (join (join (sound five14520) (join (sound five14524) (sound five14528))) (join (sound five14532) (join (sound five14536) (sound five14540))))) (join (join (join (sound five14544) (join (sound five14548) (sound five14552))) (join (sound five14556) (join (sound five14560) (sound five14564)))) (join (join (sound five14568) (join (sound five14572) (sound five14576))) (join (sound five14580) (join (sound five14584) (sound five14588)))))) : Span (FastGram.check) 14496 14592) i lo hi
end TuranK4Minus.ShapeChecks7.B151
