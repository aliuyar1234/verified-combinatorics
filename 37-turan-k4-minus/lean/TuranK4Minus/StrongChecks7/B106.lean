import TuranK4Minus.StrongHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.StrongChecks7.B106
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts6784 : run (StrongHost.check) 6784 4 = true := by decide +kernel
private theorem hosts6788 : run (StrongHost.check) 6788 4 = true := by decide +kernel
private theorem hosts6792 : run (StrongHost.check) 6792 4 = true := by decide +kernel
private theorem hosts6796 : run (StrongHost.check) 6796 4 = true := by decide +kernel
private theorem hosts6800 : run (StrongHost.check) 6800 4 = true := by decide +kernel
private theorem hosts6804 : run (StrongHost.check) 6804 4 = true := by decide +kernel
private theorem hosts6808 : run (StrongHost.check) 6808 4 = true := by decide +kernel
private theorem hosts6812 : run (StrongHost.check) 6812 4 = true := by decide +kernel
private theorem hosts6816 : run (StrongHost.check) 6816 4 = true := by decide +kernel
private theorem hosts6820 : run (StrongHost.check) 6820 4 = true := by decide +kernel
private theorem hosts6824 : run (StrongHost.check) 6824 4 = true := by decide +kernel
private theorem hosts6828 : run (StrongHost.check) 6828 4 = true := by decide +kernel
private theorem hosts6832 : run (StrongHost.check) 6832 4 = true := by decide +kernel
private theorem hosts6836 : run (StrongHost.check) 6836 4 = true := by decide +kernel
private theorem hosts6840 : run (StrongHost.check) 6840 4 = true := by decide +kernel
private theorem hosts6844 : run (StrongHost.check) 6844 4 = true := by decide +kernel
theorem hosts : Span (StrongHost.check) 6784 6848 := (join (join (join (join (sound hosts6784) (sound hosts6788)) (join (sound hosts6792) (sound hosts6796))) (join (join (sound hosts6800) (sound hosts6804)) (join (sound hosts6808) (sound hosts6812)))) (join (join (join (sound hosts6816) (sound hosts6820)) (join (sound hosts6824) (sound hosts6828))) (join (join (sound hosts6832) (sound hosts6836)) (join (sound hosts6840) (sound hosts6844)))))
end TuranK4Minus.StrongChecks7.B106
