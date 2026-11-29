import TuranK4Minus.FastHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ClassChecks7.B246
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts7872 : run (FastHost.check) 7872 4 = true := by decide +kernel
private theorem hosts7876 : run (FastHost.check) 7876 4 = true := by decide +kernel
private theorem hosts7880 : run (FastHost.check) 7880 4 = true := by decide +kernel
private theorem hosts7884 : run (FastHost.check) 7884 4 = true := by decide +kernel
private theorem hosts7888 : run (FastHost.check) 7888 4 = true := by decide +kernel
private theorem hosts7892 : run (FastHost.check) 7892 4 = true := by decide +kernel
private theorem hosts7896 : run (FastHost.check) 7896 4 = true := by decide +kernel
private theorem hosts7900 : run (FastHost.check) 7900 4 = true := by decide +kernel
theorem hosts : Span (hostOK) 7872 7904 := by
  intro i lo hi
  apply FastHost.correct
  exact ((join (join (join (sound hosts7872) (sound hosts7876)) (join (sound hosts7880) (sound hosts7884))) (join (join (sound hosts7888) (sound hosts7892)) (join (sound hosts7896) (sound hosts7900)))) : Span (FastHost.check) 7872 7904) i lo hi
end TuranK4Minus.ClassChecks7.B246
