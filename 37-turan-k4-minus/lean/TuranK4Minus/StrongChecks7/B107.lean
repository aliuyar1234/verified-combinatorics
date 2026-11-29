import TuranK4Minus.StrongHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.StrongChecks7.B107
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts6848 : run (StrongHost.check) 6848 4 = true := by decide +kernel
private theorem hosts6852 : run (StrongHost.check) 6852 4 = true := by decide +kernel
private theorem hosts6856 : run (StrongHost.check) 6856 4 = true := by decide +kernel
private theorem hosts6860 : run (StrongHost.check) 6860 4 = true := by decide +kernel
private theorem hosts6864 : run (StrongHost.check) 6864 4 = true := by decide +kernel
private theorem hosts6868 : run (StrongHost.check) 6868 4 = true := by decide +kernel
private theorem hosts6872 : run (StrongHost.check) 6872 4 = true := by decide +kernel
private theorem hosts6876 : run (StrongHost.check) 6876 4 = true := by decide +kernel
private theorem hosts6880 : run (StrongHost.check) 6880 4 = true := by decide +kernel
private theorem hosts6884 : run (StrongHost.check) 6884 4 = true := by decide +kernel
private theorem hosts6888 : run (StrongHost.check) 6888 4 = true := by decide +kernel
private theorem hosts6892 : run (StrongHost.check) 6892 4 = true := by decide +kernel
private theorem hosts6896 : run (StrongHost.check) 6896 4 = true := by decide +kernel
private theorem hosts6900 : run (StrongHost.check) 6900 4 = true := by decide +kernel
private theorem hosts6904 : run (StrongHost.check) 6904 4 = true := by decide +kernel
private theorem hosts6908 : run (StrongHost.check) 6908 4 = true := by decide +kernel
theorem hosts : Span (StrongHost.check) 6848 6912 := (join (join (join (join (sound hosts6848) (sound hosts6852)) (join (sound hosts6856) (sound hosts6860))) (join (join (sound hosts6864) (sound hosts6868)) (join (sound hosts6872) (sound hosts6876)))) (join (join (join (sound hosts6880) (sound hosts6884)) (join (sound hosts6888) (sound hosts6892))) (join (join (sound hosts6896) (sound hosts6900)) (join (sound hosts6904) (sound hosts6908)))))
end TuranK4Minus.StrongChecks7.B107
