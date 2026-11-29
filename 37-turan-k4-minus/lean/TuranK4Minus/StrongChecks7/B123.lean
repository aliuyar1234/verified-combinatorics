import TuranK4Minus.StrongHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.StrongChecks7.B123
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts7872 : run (StrongHost.check) 7872 4 = true := by decide +kernel
private theorem hosts7876 : run (StrongHost.check) 7876 4 = true := by decide +kernel
private theorem hosts7880 : run (StrongHost.check) 7880 4 = true := by decide +kernel
private theorem hosts7884 : run (StrongHost.check) 7884 4 = true := by decide +kernel
private theorem hosts7888 : run (StrongHost.check) 7888 4 = true := by decide +kernel
private theorem hosts7892 : run (StrongHost.check) 7892 4 = true := by decide +kernel
private theorem hosts7896 : run (StrongHost.check) 7896 4 = true := by decide +kernel
private theorem hosts7900 : run (StrongHost.check) 7900 4 = true := by decide +kernel
private theorem hosts7904 : run (StrongHost.check) 7904 4 = true := by decide +kernel
private theorem hosts7908 : run (StrongHost.check) 7908 4 = true := by decide +kernel
private theorem hosts7912 : run (StrongHost.check) 7912 4 = true := by decide +kernel
private theorem hosts7916 : run (StrongHost.check) 7916 4 = true := by decide +kernel
private theorem hosts7920 : run (StrongHost.check) 7920 4 = true := by decide +kernel
private theorem hosts7924 : run (StrongHost.check) 7924 4 = true := by decide +kernel
private theorem hosts7928 : run (StrongHost.check) 7928 4 = true := by decide +kernel
private theorem hosts7932 : run (StrongHost.check) 7932 4 = true := by decide +kernel
theorem hosts : Span (StrongHost.check) 7872 7936 := (join (join (join (join (sound hosts7872) (sound hosts7876)) (join (sound hosts7880) (sound hosts7884))) (join (join (sound hosts7888) (sound hosts7892)) (join (sound hosts7896) (sound hosts7900)))) (join (join (join (sound hosts7904) (sound hosts7908)) (join (sound hosts7912) (sound hosts7916))) (join (join (sound hosts7920) (sound hosts7924)) (join (sound hosts7928) (sound hosts7932)))))
end TuranK4Minus.StrongChecks7.B123
