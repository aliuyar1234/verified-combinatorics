import TuranK4Minus.FastGram
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B189
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five18144 : run (FastGram.check) 18144 4 = true := by decide +kernel
private theorem five18148 : run (FastGram.check) 18148 4 = true := by decide +kernel
private theorem five18152 : run (FastGram.check) 18152 4 = true := by decide +kernel
private theorem five18156 : run (FastGram.check) 18156 4 = true := by decide +kernel
private theorem five18160 : run (FastGram.check) 18160 4 = true := by decide +kernel
private theorem five18164 : run (FastGram.check) 18164 4 = true := by decide +kernel
private theorem five18168 : run (FastGram.check) 18168 4 = true := by decide +kernel
private theorem five18172 : run (FastGram.check) 18172 4 = true := by decide +kernel
private theorem five18176 : run (FastGram.check) 18176 4 = true := by decide +kernel
private theorem five18180 : run (FastGram.check) 18180 4 = true := by decide +kernel
private theorem five18184 : run (FastGram.check) 18184 4 = true := by decide +kernel
private theorem five18188 : run (FastGram.check) 18188 4 = true := by decide +kernel
private theorem five18192 : run (FastGram.check) 18192 4 = true := by decide +kernel
private theorem five18196 : run (FastGram.check) 18196 4 = true := by decide +kernel
private theorem five18200 : run (FastGram.check) 18200 4 = true := by decide +kernel
private theorem five18204 : run (FastGram.check) 18204 4 = true := by decide +kernel
private theorem five18208 : run (FastGram.check) 18208 4 = true := by decide +kernel
private theorem five18212 : run (FastGram.check) 18212 4 = true := by decide +kernel
private theorem five18216 : run (FastGram.check) 18216 4 = true := by decide +kernel
private theorem five18220 : run (FastGram.check) 18220 4 = true := by decide +kernel
private theorem five18224 : run (FastGram.check) 18224 4 = true := by decide +kernel
private theorem five18228 : run (FastGram.check) 18228 4 = true := by decide +kernel
private theorem five18232 : run (FastGram.check) 18232 4 = true := by decide +kernel
private theorem five18236 : run (FastGram.check) 18236 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 18144 18240 := by
  intro i lo hi
  rw [← FastGram.check_eq]
  exact ((join (join (join (join (sound five18144) (join (sound five18148) (sound five18152))) (join (sound five18156) (join (sound five18160) (sound five18164)))) (join (join (sound five18168) (join (sound five18172) (sound five18176))) (join (sound five18180) (join (sound five18184) (sound five18188))))) (join (join (join (sound five18192) (join (sound five18196) (sound five18200))) (join (sound five18204) (join (sound five18208) (sound five18212)))) (join (join (sound five18216) (join (sound five18220) (sound five18224))) (join (sound five18228) (join (sound five18232) (sound five18236)))))) : Span (FastGram.check) 18144 18240) i lo hi
end TuranK4Minus.ShapeChecks7.B189
