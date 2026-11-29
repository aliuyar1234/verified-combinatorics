import TuranK4Minus.ClassKernel7
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B62
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts1984 : run (hostOK) 1984 4 = true := by decide +kernel
private theorem hosts1988 : run (hostOK) 1988 4 = true := by decide +kernel
private theorem hosts1992 : run (hostOK) 1992 4 = true := by decide +kernel
private theorem hosts1996 : run (hostOK) 1996 4 = true := by decide +kernel
private theorem hosts2000 : run (hostOK) 2000 4 = true := by decide +kernel
private theorem hosts2004 : run (hostOK) 2004 4 = true := by decide +kernel
private theorem hosts2008 : run (hostOK) 2008 4 = true := by decide +kernel
private theorem hosts2012 : run (hostOK) 2012 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 1984 2016 := (join (join (join (sound hosts1984) (sound hosts1988)) (join (sound hosts1992) (sound hosts1996))) (join (join (sound hosts2000) (sound hosts2004)) (join (sound hosts2008) (sound hosts2012))))
end TuranK4Minus.ClassChecks7.B62
