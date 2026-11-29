import TuranK4Minus.StrongHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.StrongChecks7.B31
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts1984 : run (StrongHost.check) 1984 4 = true := by decide +kernel
private theorem hosts1988 : run (StrongHost.check) 1988 4 = true := by decide +kernel
private theorem hosts1992 : run (StrongHost.check) 1992 4 = true := by decide +kernel
private theorem hosts1996 : run (StrongHost.check) 1996 4 = true := by decide +kernel
private theorem hosts2000 : run (StrongHost.check) 2000 4 = true := by decide +kernel
private theorem hosts2004 : run (StrongHost.check) 2004 4 = true := by decide +kernel
private theorem hosts2008 : run (StrongHost.check) 2008 4 = true := by decide +kernel
private theorem hosts2012 : run (StrongHost.check) 2012 4 = true := by decide +kernel
private theorem hosts2016 : run (StrongHost.check) 2016 4 = true := by decide +kernel
private theorem hosts2020 : run (StrongHost.check) 2020 4 = true := by decide +kernel
private theorem hosts2024 : run (StrongHost.check) 2024 4 = true := by decide +kernel
private theorem hosts2028 : run (StrongHost.check) 2028 4 = true := by decide +kernel
private theorem hosts2032 : run (StrongHost.check) 2032 4 = true := by decide +kernel
private theorem hosts2036 : run (StrongHost.check) 2036 4 = true := by decide +kernel
private theorem hosts2040 : run (StrongHost.check) 2040 4 = true := by decide +kernel
private theorem hosts2044 : run (StrongHost.check) 2044 4 = true := by decide +kernel
theorem hosts : Span (StrongHost.check) 1984 2048 := (join (join (join (join (sound hosts1984) (sound hosts1988)) (join (sound hosts1992) (sound hosts1996))) (join (join (sound hosts2000) (sound hosts2004)) (join (sound hosts2008) (sound hosts2012)))) (join (join (join (sound hosts2016) (sound hosts2020)) (join (sound hosts2024) (sound hosts2028))) (join (join (sound hosts2032) (sound hosts2036)) (join (sound hosts2040) (sound hosts2044)))))
end TuranK4Minus.StrongChecks7.B31
