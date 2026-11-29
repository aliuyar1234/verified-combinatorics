import TuranK4Minus.FastGram
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B137
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five13152 : run (FastGram.check) 13152 4 = true := by decide +kernel
private theorem five13156 : run (FastGram.check) 13156 4 = true := by decide +kernel
private theorem five13160 : run (FastGram.check) 13160 4 = true := by decide +kernel
private theorem five13164 : run (FastGram.check) 13164 4 = true := by decide +kernel
private theorem five13168 : run (FastGram.check) 13168 4 = true := by decide +kernel
private theorem five13172 : run (FastGram.check) 13172 4 = true := by decide +kernel
private theorem five13176 : run (FastGram.check) 13176 4 = true := by decide +kernel
private theorem five13180 : run (FastGram.check) 13180 4 = true := by decide +kernel
private theorem five13184 : run (FastGram.check) 13184 4 = true := by decide +kernel
private theorem five13188 : run (FastGram.check) 13188 4 = true := by decide +kernel
private theorem five13192 : run (FastGram.check) 13192 4 = true := by decide +kernel
private theorem five13196 : run (FastGram.check) 13196 4 = true := by decide +kernel
private theorem five13200 : run (FastGram.check) 13200 4 = true := by decide +kernel
private theorem five13204 : run (FastGram.check) 13204 4 = true := by decide +kernel
private theorem five13208 : run (FastGram.check) 13208 4 = true := by decide +kernel
private theorem five13212 : run (FastGram.check) 13212 4 = true := by decide +kernel
private theorem five13216 : run (FastGram.check) 13216 4 = true := by decide +kernel
private theorem five13220 : run (FastGram.check) 13220 4 = true := by decide +kernel
private theorem five13224 : run (FastGram.check) 13224 4 = true := by decide +kernel
private theorem five13228 : run (FastGram.check) 13228 4 = true := by decide +kernel
private theorem five13232 : run (FastGram.check) 13232 4 = true := by decide +kernel
private theorem five13236 : run (FastGram.check) 13236 4 = true := by decide +kernel
private theorem five13240 : run (FastGram.check) 13240 4 = true := by decide +kernel
private theorem five13244 : run (FastGram.check) 13244 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 13152 13248 := by
  intro i lo hi
  rw [← FastGram.check_eq]
  exact ((join (join (join (join (sound five13152) (join (sound five13156) (sound five13160))) (join (sound five13164) (join (sound five13168) (sound five13172)))) (join (join (sound five13176) (join (sound five13180) (sound five13184))) (join (sound five13188) (join (sound five13192) (sound five13196))))) (join (join (join (sound five13200) (join (sound five13204) (sound five13208))) (join (sound five13212) (join (sound five13216) (sound five13220)))) (join (join (sound five13224) (join (sound five13228) (sound five13232))) (join (sound five13236) (join (sound five13240) (sound five13244)))))) : Span (FastGram.check) 13152 13248) i lo hi
end TuranK4Minus.ShapeChecks7.B137
