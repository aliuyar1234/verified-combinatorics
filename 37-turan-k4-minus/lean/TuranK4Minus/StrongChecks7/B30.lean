import TuranK4Minus.StrongHost
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.StrongChecks7.B30
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem hosts1920 : run (StrongHost.check) 1920 4 = true := by decide +kernel
private theorem hosts1924 : run (StrongHost.check) 1924 4 = true := by decide +kernel
private theorem hosts1928 : run (StrongHost.check) 1928 4 = true := by decide +kernel
private theorem hosts1932 : run (StrongHost.check) 1932 4 = true := by decide +kernel
private theorem hosts1936 : run (StrongHost.check) 1936 4 = true := by decide +kernel
private theorem hosts1940 : run (StrongHost.check) 1940 4 = true := by decide +kernel
private theorem hosts1944 : run (StrongHost.check) 1944 4 = true := by decide +kernel
private theorem hosts1948 : run (StrongHost.check) 1948 4 = true := by decide +kernel
private theorem hosts1952 : run (StrongHost.check) 1952 4 = true := by decide +kernel
private theorem hosts1956 : run (StrongHost.check) 1956 4 = true := by decide +kernel
private theorem hosts1960 : run (StrongHost.check) 1960 4 = true := by decide +kernel
private theorem hosts1964 : run (StrongHost.check) 1964 4 = true := by decide +kernel
private theorem hosts1968 : run (StrongHost.check) 1968 4 = true := by decide +kernel
private theorem hosts1972 : run (StrongHost.check) 1972 4 = true := by decide +kernel
private theorem hosts1976 : run (StrongHost.check) 1976 4 = true := by decide +kernel
private theorem hosts1980 : run (StrongHost.check) 1980 4 = true := by decide +kernel
theorem hosts : Span (StrongHost.check) 1920 1984 := (join (join (join (join (sound hosts1920) (sound hosts1924)) (join (sound hosts1928) (sound hosts1932))) (join (join (sound hosts1936) (sound hosts1940)) (join (sound hosts1944) (sound hosts1948)))) (join (join (join (sound hosts1952) (sound hosts1956)) (join (sound hosts1960) (sound hosts1964))) (join (join (sound hosts1968) (sound hosts1972)) (join (sound hosts1976) (sound hosts1980)))))
end TuranK4Minus.StrongChecks7.B30
