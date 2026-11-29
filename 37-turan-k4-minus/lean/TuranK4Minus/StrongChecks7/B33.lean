import TuranK4Minus.StrongHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.StrongChecks7.B33
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts2112 : run (StrongHost.check) 2112 4 = true := by decide +kernel
private theorem hosts2116 : run (StrongHost.check) 2116 4 = true := by decide +kernel
private theorem hosts2120 : run (StrongHost.check) 2120 4 = true := by decide +kernel
private theorem hosts2124 : run (StrongHost.check) 2124 4 = true := by decide +kernel
private theorem hosts2128 : run (StrongHost.check) 2128 4 = true := by decide +kernel
private theorem hosts2132 : run (StrongHost.check) 2132 4 = true := by decide +kernel
private theorem hosts2136 : run (StrongHost.check) 2136 4 = true := by decide +kernel
private theorem hosts2140 : run (StrongHost.check) 2140 4 = true := by decide +kernel
private theorem hosts2144 : run (StrongHost.check) 2144 4 = true := by decide +kernel
private theorem hosts2148 : run (StrongHost.check) 2148 4 = true := by decide +kernel
private theorem hosts2152 : run (StrongHost.check) 2152 4 = true := by decide +kernel
private theorem hosts2156 : run (StrongHost.check) 2156 4 = true := by decide +kernel
private theorem hosts2160 : run (StrongHost.check) 2160 4 = true := by decide +kernel
private theorem hosts2164 : run (StrongHost.check) 2164 4 = true := by decide +kernel
private theorem hosts2168 : run (StrongHost.check) 2168 4 = true := by decide +kernel
private theorem hosts2172 : run (StrongHost.check) 2172 4 = true := by decide +kernel
theorem hosts : Span (StrongHost.check) 2112 2176 := (join (join (join (join (sound hosts2112) (sound hosts2116)) (join (sound hosts2120) (sound hosts2124))) (join (join (sound hosts2128) (sound hosts2132)) (join (sound hosts2136) (sound hosts2140)))) (join (join (join (sound hosts2144) (sound hosts2148)) (join (sound hosts2152) (sound hosts2156))) (join (join (sound hosts2160) (sound hosts2164)) (join (sound hosts2168) (sound hosts2172)))))
end TuranK4Minus.StrongChecks7.B33
