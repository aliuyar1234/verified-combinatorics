import TuranK4Minus.JointEval
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.JointShapeChecks7.B16
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five2048 : run (JointEval.check .five) 2048 4 = true := by decide +kernel
private theorem five2052 : run (JointEval.check .five) 2052 4 = true := by decide +kernel
private theorem five2056 : run (JointEval.check .five) 2056 4 = true := by decide +kernel
private theorem five2060 : run (JointEval.check .five) 2060 4 = true := by decide +kernel
private theorem five2064 : run (JointEval.check .five) 2064 4 = true := by decide +kernel
private theorem five2068 : run (JointEval.check .five) 2068 4 = true := by decide +kernel
private theorem five2072 : run (JointEval.check .five) 2072 4 = true := by decide +kernel
private theorem five2076 : run (JointEval.check .five) 2076 4 = true := by decide +kernel
private theorem five2080 : run (JointEval.check .five) 2080 4 = true := by decide +kernel
private theorem five2084 : run (JointEval.check .five) 2084 4 = true := by decide +kernel
private theorem five2088 : run (JointEval.check .five) 2088 4 = true := by decide +kernel
private theorem five2092 : run (JointEval.check .five) 2092 4 = true := by decide +kernel
private theorem five2096 : run (JointEval.check .five) 2096 4 = true := by decide +kernel
private theorem five2100 : run (JointEval.check .five) 2100 4 = true := by decide +kernel
private theorem five2104 : run (JointEval.check .five) 2104 4 = true := by decide +kernel
private theorem five2108 : run (JointEval.check .five) 2108 4 = true := by decide +kernel
private theorem five2112 : run (JointEval.check .five) 2112 4 = true := by decide +kernel
private theorem five2116 : run (JointEval.check .five) 2116 4 = true := by decide +kernel
private theorem five2120 : run (JointEval.check .five) 2120 4 = true := by decide +kernel
private theorem five2124 : run (JointEval.check .five) 2124 4 = true := by decide +kernel
private theorem five2128 : run (JointEval.check .five) 2128 4 = true := by decide +kernel
private theorem five2132 : run (JointEval.check .five) 2132 4 = true := by decide +kernel
private theorem five2136 : run (JointEval.check .five) 2136 4 = true := by decide +kernel
private theorem five2140 : run (JointEval.check .five) 2140 4 = true := by decide +kernel
private theorem five2144 : run (JointEval.check .five) 2144 4 = true := by decide +kernel
private theorem five2148 : run (JointEval.check .five) 2148 4 = true := by decide +kernel
private theorem five2152 : run (JointEval.check .five) 2152 4 = true := by decide +kernel
private theorem five2156 : run (JointEval.check .five) 2156 4 = true := by decide +kernel
private theorem five2160 : run (JointEval.check .five) 2160 4 = true := by decide +kernel
private theorem five2164 : run (JointEval.check .five) 2164 4 = true := by decide +kernel
private theorem five2168 : run (JointEval.check .five) 2168 4 = true := by decide +kernel
private theorem five2172 : run (JointEval.check .five) 2172 4 = true := by decide +kernel
theorem five : Span (JointEval.check .five) 2048 2176 := (join (join (join (join (join (sound five2048) (sound five2052)) (join (sound five2056) (sound five2060))) (join (join (sound five2064) (sound five2068)) (join (sound five2072) (sound five2076)))) (join (join (join (sound five2080) (sound five2084)) (join (sound five2088) (sound five2092))) (join (join (sound five2096) (sound five2100)) (join (sound five2104) (sound five2108))))) (join (join (join (join (sound five2112) (sound five2116)) (join (sound five2120) (sound five2124))) (join (join (sound five2128) (sound five2132)) (join (sound five2136) (sound five2140)))) (join (join (join (sound five2144) (sound five2148)) (join (sound five2152) (sound five2156))) (join (join (sound five2160) (sound five2164)) (join (sound five2168) (sound five2172))))))
end TuranK4Minus.JointShapeChecks7.B16
