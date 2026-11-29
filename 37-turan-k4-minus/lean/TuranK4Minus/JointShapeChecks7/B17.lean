import TuranK4Minus.JointEval
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.JointShapeChecks7.B17
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five2176 : run (JointEval.check .five) 2176 4 = true := by decide +kernel
private theorem five2180 : run (JointEval.check .five) 2180 4 = true := by decide +kernel
private theorem five2184 : run (JointEval.check .five) 2184 4 = true := by decide +kernel
private theorem five2188 : run (JointEval.check .five) 2188 4 = true := by decide +kernel
private theorem five2192 : run (JointEval.check .five) 2192 4 = true := by decide +kernel
private theorem five2196 : run (JointEval.check .five) 2196 4 = true := by decide +kernel
private theorem five2200 : run (JointEval.check .five) 2200 4 = true := by decide +kernel
private theorem five2204 : run (JointEval.check .five) 2204 4 = true := by decide +kernel
private theorem five2208 : run (JointEval.check .five) 2208 4 = true := by decide +kernel
private theorem five2212 : run (JointEval.check .five) 2212 4 = true := by decide +kernel
private theorem five2216 : run (JointEval.check .five) 2216 4 = true := by decide +kernel
private theorem five2220 : run (JointEval.check .five) 2220 4 = true := by decide +kernel
private theorem five2224 : run (JointEval.check .five) 2224 4 = true := by decide +kernel
private theorem five2228 : run (JointEval.check .five) 2228 4 = true := by decide +kernel
private theorem five2232 : run (JointEval.check .five) 2232 4 = true := by decide +kernel
private theorem five2236 : run (JointEval.check .five) 2236 4 = true := by decide +kernel
private theorem five2240 : run (JointEval.check .five) 2240 4 = true := by decide +kernel
private theorem five2244 : run (JointEval.check .five) 2244 4 = true := by decide +kernel
private theorem five2248 : run (JointEval.check .five) 2248 4 = true := by decide +kernel
private theorem five2252 : run (JointEval.check .five) 2252 4 = true := by decide +kernel
private theorem five2256 : run (JointEval.check .five) 2256 4 = true := by decide +kernel
private theorem five2260 : run (JointEval.check .five) 2260 4 = true := by decide +kernel
private theorem five2264 : run (JointEval.check .five) 2264 4 = true := by decide +kernel
private theorem five2268 : run (JointEval.check .five) 2268 4 = true := by decide +kernel
private theorem five2272 : run (JointEval.check .five) 2272 4 = true := by decide +kernel
private theorem five2276 : run (JointEval.check .five) 2276 4 = true := by decide +kernel
private theorem five2280 : run (JointEval.check .five) 2280 4 = true := by decide +kernel
private theorem five2284 : run (JointEval.check .five) 2284 4 = true := by decide +kernel
private theorem five2288 : run (JointEval.check .five) 2288 4 = true := by decide +kernel
private theorem five2292 : run (JointEval.check .five) 2292 4 = true := by decide +kernel
private theorem five2296 : run (JointEval.check .five) 2296 4 = true := by decide +kernel
private theorem five2300 : run (JointEval.check .five) 2300 4 = true := by decide +kernel
theorem five : Span (JointEval.check .five) 2176 2304 := (join (join (join (join (join (sound five2176) (sound five2180)) (join (sound five2184) (sound five2188))) (join (join (sound five2192) (sound five2196)) (join (sound five2200) (sound five2204)))) (join (join (join (sound five2208) (sound five2212)) (join (sound five2216) (sound five2220))) (join (join (sound five2224) (sound five2228)) (join (sound five2232) (sound five2236))))) (join (join (join (join (sound five2240) (sound five2244)) (join (sound five2248) (sound five2252))) (join (join (sound five2256) (sound five2260)) (join (sound five2264) (sound five2268)))) (join (join (join (sound five2272) (sound five2276)) (join (sound five2280) (sound five2284))) (join (join (sound five2288) (sound five2292)) (join (sound five2296) (sound five2300))))))
end TuranK4Minus.JointShapeChecks7.B17
