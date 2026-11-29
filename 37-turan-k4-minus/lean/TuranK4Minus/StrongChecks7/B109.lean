import TuranK4Minus.StrongHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.StrongChecks7.B109
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts6976 : run (StrongHost.check) 6976 4 = true := by decide +kernel
private theorem hosts6980 : run (StrongHost.check) 6980 4 = true := by decide +kernel
private theorem hosts6984 : run (StrongHost.check) 6984 4 = true := by decide +kernel
private theorem hosts6988 : run (StrongHost.check) 6988 4 = true := by decide +kernel
private theorem hosts6992 : run (StrongHost.check) 6992 4 = true := by decide +kernel
private theorem hosts6996 : run (StrongHost.check) 6996 4 = true := by decide +kernel
private theorem hosts7000 : run (StrongHost.check) 7000 4 = true := by decide +kernel
private theorem hosts7004 : run (StrongHost.check) 7004 4 = true := by decide +kernel
private theorem hosts7008 : run (StrongHost.check) 7008 4 = true := by decide +kernel
private theorem hosts7012 : run (StrongHost.check) 7012 4 = true := by decide +kernel
private theorem hosts7016 : run (StrongHost.check) 7016 4 = true := by decide +kernel
private theorem hosts7020 : run (StrongHost.check) 7020 4 = true := by decide +kernel
private theorem hosts7024 : run (StrongHost.check) 7024 4 = true := by decide +kernel
private theorem hosts7028 : run (StrongHost.check) 7028 4 = true := by decide +kernel
private theorem hosts7032 : run (StrongHost.check) 7032 4 = true := by decide +kernel
private theorem hosts7036 : run (StrongHost.check) 7036 4 = true := by decide +kernel
theorem hosts : Span (StrongHost.check) 6976 7040 := (join (join (join (join (sound hosts6976) (sound hosts6980)) (join (sound hosts6984) (sound hosts6988))) (join (join (sound hosts6992) (sound hosts6996)) (join (sound hosts7000) (sound hosts7004)))) (join (join (join (sound hosts7008) (sound hosts7012)) (join (sound hosts7016) (sound hosts7020))) (join (join (sound hosts7024) (sound hosts7028)) (join (sound hosts7032) (sound hosts7036)))))
end TuranK4Minus.StrongChecks7.B109
