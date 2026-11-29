import TuranK4Minus.FastGram
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B120
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five11520 : run (FastGram.check) 11520 4 = true := by decide +kernel
private theorem five11524 : run (FastGram.check) 11524 4 = true := by decide +kernel
private theorem five11528 : run (FastGram.check) 11528 4 = true := by decide +kernel
private theorem five11532 : run (FastGram.check) 11532 4 = true := by decide +kernel
private theorem five11536 : run (FastGram.check) 11536 4 = true := by decide +kernel
private theorem five11540 : run (FastGram.check) 11540 4 = true := by decide +kernel
private theorem five11544 : run (FastGram.check) 11544 4 = true := by decide +kernel
private theorem five11548 : run (FastGram.check) 11548 4 = true := by decide +kernel
private theorem five11552 : run (FastGram.check) 11552 4 = true := by decide +kernel
private theorem five11556 : run (FastGram.check) 11556 4 = true := by decide +kernel
private theorem five11560 : run (FastGram.check) 11560 4 = true := by decide +kernel
private theorem five11564 : run (FastGram.check) 11564 4 = true := by decide +kernel
private theorem five11568 : run (FastGram.check) 11568 4 = true := by decide +kernel
private theorem five11572 : run (FastGram.check) 11572 4 = true := by decide +kernel
private theorem five11576 : run (FastGram.check) 11576 4 = true := by decide +kernel
private theorem five11580 : run (FastGram.check) 11580 4 = true := by decide +kernel
private theorem five11584 : run (FastGram.check) 11584 4 = true := by decide +kernel
private theorem five11588 : run (FastGram.check) 11588 4 = true := by decide +kernel
private theorem five11592 : run (FastGram.check) 11592 4 = true := by decide +kernel
private theorem five11596 : run (FastGram.check) 11596 4 = true := by decide +kernel
private theorem five11600 : run (FastGram.check) 11600 4 = true := by decide +kernel
private theorem five11604 : run (FastGram.check) 11604 4 = true := by decide +kernel
private theorem five11608 : run (FastGram.check) 11608 4 = true := by decide +kernel
private theorem five11612 : run (FastGram.check) 11612 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 11520 11616 := by
  intro i lo hi
  rw [← FastGram.check_eq]
  exact ((join (join (join (join (sound five11520) (join (sound five11524) (sound five11528))) (join (sound five11532) (join (sound five11536) (sound five11540)))) (join (join (sound five11544) (join (sound five11548) (sound five11552))) (join (sound five11556) (join (sound five11560) (sound five11564))))) (join (join (join (sound five11568) (join (sound five11572) (sound five11576))) (join (sound five11580) (join (sound five11584) (sound five11588)))) (join (join (sound five11592) (join (sound five11596) (sound five11600))) (join (sound five11604) (join (sound five11608) (sound five11612)))))) : Span (FastGram.check) 11520 11616) i lo hi
end TuranK4Minus.ShapeChecks7.B120
