import TuranK4Minus.StrongHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.StrongChecks7.B75
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts4800 : run (StrongHost.check) 4800 4 = true := by decide +kernel
private theorem hosts4804 : run (StrongHost.check) 4804 4 = true := by decide +kernel
private theorem hosts4808 : run (StrongHost.check) 4808 4 = true := by decide +kernel
private theorem hosts4812 : run (StrongHost.check) 4812 4 = true := by decide +kernel
private theorem hosts4816 : run (StrongHost.check) 4816 4 = true := by decide +kernel
private theorem hosts4820 : run (StrongHost.check) 4820 4 = true := by decide +kernel
private theorem hosts4824 : run (StrongHost.check) 4824 4 = true := by decide +kernel
private theorem hosts4828 : run (StrongHost.check) 4828 4 = true := by decide +kernel
private theorem hosts4832 : run (StrongHost.check) 4832 4 = true := by decide +kernel
private theorem hosts4836 : run (StrongHost.check) 4836 4 = true := by decide +kernel
private theorem hosts4840 : run (StrongHost.check) 4840 4 = true := by decide +kernel
private theorem hosts4844 : run (StrongHost.check) 4844 4 = true := by decide +kernel
private theorem hosts4848 : run (StrongHost.check) 4848 4 = true := by decide +kernel
private theorem hosts4852 : run (StrongHost.check) 4852 4 = true := by decide +kernel
private theorem hosts4856 : run (StrongHost.check) 4856 4 = true := by decide +kernel
private theorem hosts4860 : run (StrongHost.check) 4860 4 = true := by decide +kernel
theorem hosts : Span (StrongHost.check) 4800 4864 := (join (join (join (join (sound hosts4800) (sound hosts4804)) (join (sound hosts4808) (sound hosts4812))) (join (join (sound hosts4816) (sound hosts4820)) (join (sound hosts4824) (sound hosts4828)))) (join (join (join (sound hosts4832) (sound hosts4836)) (join (sound hosts4840) (sound hosts4844))) (join (join (sound hosts4848) (sound hosts4852)) (join (sound hosts4856) (sound hosts4860)))))
end TuranK4Minus.StrongChecks7.B75
