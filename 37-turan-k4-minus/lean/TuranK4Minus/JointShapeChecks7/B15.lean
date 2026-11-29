import TuranK4Minus.JointEval
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.JointShapeChecks7.B15
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five1920 : run (JointEval.check .five) 1920 4 = true := by decide +kernel
private theorem five1924 : run (JointEval.check .five) 1924 4 = true := by decide +kernel
private theorem five1928 : run (JointEval.check .five) 1928 4 = true := by decide +kernel
private theorem five1932 : run (JointEval.check .five) 1932 4 = true := by decide +kernel
private theorem five1936 : run (JointEval.check .five) 1936 4 = true := by decide +kernel
private theorem five1940 : run (JointEval.check .five) 1940 4 = true := by decide +kernel
private theorem five1944 : run (JointEval.check .five) 1944 4 = true := by decide +kernel
private theorem five1948 : run (JointEval.check .five) 1948 4 = true := by decide +kernel
private theorem five1952 : run (JointEval.check .five) 1952 4 = true := by decide +kernel
private theorem five1956 : run (JointEval.check .five) 1956 4 = true := by decide +kernel
private theorem five1960 : run (JointEval.check .five) 1960 4 = true := by decide +kernel
private theorem five1964 : run (JointEval.check .five) 1964 4 = true := by decide +kernel
private theorem five1968 : run (JointEval.check .five) 1968 4 = true := by decide +kernel
private theorem five1972 : run (JointEval.check .five) 1972 4 = true := by decide +kernel
private theorem five1976 : run (JointEval.check .five) 1976 4 = true := by decide +kernel
private theorem five1980 : run (JointEval.check .five) 1980 4 = true := by decide +kernel
private theorem five1984 : run (JointEval.check .five) 1984 4 = true := by decide +kernel
private theorem five1988 : run (JointEval.check .five) 1988 4 = true := by decide +kernel
private theorem five1992 : run (JointEval.check .five) 1992 4 = true := by decide +kernel
private theorem five1996 : run (JointEval.check .five) 1996 4 = true := by decide +kernel
private theorem five2000 : run (JointEval.check .five) 2000 4 = true := by decide +kernel
private theorem five2004 : run (JointEval.check .five) 2004 4 = true := by decide +kernel
private theorem five2008 : run (JointEval.check .five) 2008 4 = true := by decide +kernel
private theorem five2012 : run (JointEval.check .five) 2012 4 = true := by decide +kernel
private theorem five2016 : run (JointEval.check .five) 2016 4 = true := by decide +kernel
private theorem five2020 : run (JointEval.check .five) 2020 4 = true := by decide +kernel
private theorem five2024 : run (JointEval.check .five) 2024 4 = true := by decide +kernel
private theorem five2028 : run (JointEval.check .five) 2028 4 = true := by decide +kernel
private theorem five2032 : run (JointEval.check .five) 2032 4 = true := by decide +kernel
private theorem five2036 : run (JointEval.check .five) 2036 4 = true := by decide +kernel
private theorem five2040 : run (JointEval.check .five) 2040 4 = true := by decide +kernel
private theorem five2044 : run (JointEval.check .five) 2044 4 = true := by decide +kernel
theorem five : Span (JointEval.check .five) 1920 2048 := (join (join (join (join (join (sound five1920) (sound five1924)) (join (sound five1928) (sound five1932))) (join (join (sound five1936) (sound five1940)) (join (sound five1944) (sound five1948)))) (join (join (join (sound five1952) (sound five1956)) (join (sound five1960) (sound five1964))) (join (join (sound five1968) (sound five1972)) (join (sound five1976) (sound five1980))))) (join (join (join (join (sound five1984) (sound five1988)) (join (sound five1992) (sound five1996))) (join (join (sound five2000) (sound five2004)) (join (sound five2008) (sound five2012)))) (join (join (join (sound five2016) (sound five2020)) (join (sound five2024) (sound five2028))) (join (join (sound five2032) (sound five2036)) (join (sound five2040) (sound five2044))))))
end TuranK4Minus.JointShapeChecks7.B15
