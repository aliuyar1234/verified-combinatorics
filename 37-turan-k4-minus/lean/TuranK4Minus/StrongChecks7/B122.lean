import TuranK4Minus.StrongHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.StrongChecks7.B122
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts7808 : run (StrongHost.check) 7808 4 = true := by decide +kernel
private theorem hosts7812 : run (StrongHost.check) 7812 4 = true := by decide +kernel
private theorem hosts7816 : run (StrongHost.check) 7816 4 = true := by decide +kernel
private theorem hosts7820 : run (StrongHost.check) 7820 4 = true := by decide +kernel
private theorem hosts7824 : run (StrongHost.check) 7824 4 = true := by decide +kernel
private theorem hosts7828 : run (StrongHost.check) 7828 4 = true := by decide +kernel
private theorem hosts7832 : run (StrongHost.check) 7832 4 = true := by decide +kernel
private theorem hosts7836 : run (StrongHost.check) 7836 4 = true := by decide +kernel
private theorem hosts7840 : run (StrongHost.check) 7840 4 = true := by decide +kernel
private theorem hosts7844 : run (StrongHost.check) 7844 4 = true := by decide +kernel
private theorem hosts7848 : run (StrongHost.check) 7848 4 = true := by decide +kernel
private theorem hosts7852 : run (StrongHost.check) 7852 4 = true := by decide +kernel
private theorem hosts7856 : run (StrongHost.check) 7856 4 = true := by decide +kernel
private theorem hosts7860 : run (StrongHost.check) 7860 4 = true := by decide +kernel
private theorem hosts7864 : run (StrongHost.check) 7864 4 = true := by decide +kernel
private theorem hosts7868 : run (StrongHost.check) 7868 4 = true := by decide +kernel
theorem hosts : Span (StrongHost.check) 7808 7872 := (join (join (join (join (sound hosts7808) (sound hosts7812)) (join (sound hosts7816) (sound hosts7820))) (join (join (sound hosts7824) (sound hosts7828)) (join (sound hosts7832) (sound hosts7836)))) (join (join (join (sound hosts7840) (sound hosts7844)) (join (sound hosts7848) (sound hosts7852))) (join (join (sound hosts7856) (sound hosts7860)) (join (sound hosts7864) (sound hosts7868)))))
end TuranK4Minus.StrongChecks7.B122
