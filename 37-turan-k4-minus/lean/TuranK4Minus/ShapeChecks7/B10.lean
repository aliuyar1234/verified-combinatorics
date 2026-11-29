import TuranK4Minus.ShapeKernel
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B10
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem three960 : run (fastShapeOK .three) 960 4 = true := by decide +kernel
private theorem three964 : run (fastShapeOK .three) 964 4 = true := by decide +kernel
private theorem three968 : run (fastShapeOK .three) 968 4 = true := by decide +kernel
private theorem three972 : run (fastShapeOK .three) 972 4 = true := by decide +kernel
private theorem three976 : run (fastShapeOK .three) 976 4 = true := by decide +kernel
private theorem three980 : run (fastShapeOK .three) 980 4 = true := by decide +kernel
private theorem three984 : run (fastShapeOK .three) 984 4 = true := by decide +kernel
private theorem three988 : run (fastShapeOK .three) 988 4 = true := by decide +kernel
private theorem three992 : run (fastShapeOK .three) 992 4 = true := by decide +kernel
private theorem three996 : run (fastShapeOK .three) 996 4 = true := by decide +kernel
private theorem three1000 : run (fastShapeOK .three) 1000 4 = true := by decide +kernel
private theorem three1004 : run (fastShapeOK .three) 1004 4 = true := by decide +kernel
private theorem three1008 : run (fastShapeOK .three) 1008 4 = true := by decide +kernel
private theorem three1012 : run (fastShapeOK .three) 1012 4 = true := by decide +kernel
private theorem three1016 : run (fastShapeOK .three) 1016 4 = true := by decide +kernel
private theorem three1020 : run (fastShapeOK .three) 1020 4 = true := by decide +kernel
private theorem three1024 : run (fastShapeOK .three) 1024 4 = true := by decide +kernel
private theorem three1028 : run (fastShapeOK .three) 1028 4 = true := by decide +kernel
private theorem three1032 : run (fastShapeOK .three) 1032 4 = true := by decide +kernel
private theorem three1036 : run (fastShapeOK .three) 1036 4 = true := by decide +kernel
private theorem three1040 : run (fastShapeOK .three) 1040 4 = true := by decide +kernel
private theorem three1044 : run (fastShapeOK .three) 1044 4 = true := by decide +kernel
private theorem three1048 : run (fastShapeOK .three) 1048 4 = true := by decide +kernel
private theorem three1052 : run (fastShapeOK .three) 1052 4 = true := by decide +kernel
theorem three : Span (fastShapeOK .three) 960 1056 := (join (join (join (join (sound three960) (join (sound three964) (sound three968))) (join (sound three972) (join (sound three976) (sound three980)))) (join (join (sound three984) (join (sound three988) (sound three992))) (join (sound three996) (join (sound three1000) (sound three1004))))) (join (join (join (sound three1008) (join (sound three1012) (sound three1016))) (join (sound three1020) (join (sound three1024) (sound three1028)))) (join (join (sound three1032) (join (sound three1036) (sound three1040))) (join (sound three1044) (join (sound three1048) (sound three1052))))))
private theorem five960 : run (fastShapeOK .five) 960 4 = true := by decide +kernel
private theorem five964 : run (fastShapeOK .five) 964 4 = true := by decide +kernel
private theorem five968 : run (fastShapeOK .five) 968 4 = true := by decide +kernel
private theorem five972 : run (fastShapeOK .five) 972 4 = true := by decide +kernel
private theorem five976 : run (fastShapeOK .five) 976 4 = true := by decide +kernel
private theorem five980 : run (fastShapeOK .five) 980 4 = true := by decide +kernel
private theorem five984 : run (fastShapeOK .five) 984 4 = true := by decide +kernel
private theorem five988 : run (fastShapeOK .five) 988 4 = true := by decide +kernel
private theorem five992 : run (fastShapeOK .five) 992 4 = true := by decide +kernel
private theorem five996 : run (fastShapeOK .five) 996 4 = true := by decide +kernel
private theorem five1000 : run (fastShapeOK .five) 1000 4 = true := by decide +kernel
private theorem five1004 : run (fastShapeOK .five) 1004 4 = true := by decide +kernel
private theorem five1008 : run (fastShapeOK .five) 1008 4 = true := by decide +kernel
private theorem five1012 : run (fastShapeOK .five) 1012 4 = true := by decide +kernel
private theorem five1016 : run (fastShapeOK .five) 1016 4 = true := by decide +kernel
private theorem five1020 : run (fastShapeOK .five) 1020 4 = true := by decide +kernel
private theorem five1024 : run (fastShapeOK .five) 1024 4 = true := by decide +kernel
private theorem five1028 : run (fastShapeOK .five) 1028 4 = true := by decide +kernel
private theorem five1032 : run (fastShapeOK .five) 1032 4 = true := by decide +kernel
private theorem five1036 : run (fastShapeOK .five) 1036 4 = true := by decide +kernel
private theorem five1040 : run (fastShapeOK .five) 1040 4 = true := by decide +kernel
private theorem five1044 : run (fastShapeOK .five) 1044 4 = true := by decide +kernel
private theorem five1048 : run (fastShapeOK .five) 1048 4 = true := by decide +kernel
private theorem five1052 : run (fastShapeOK .five) 1052 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 960 1056 := (join (join (join (join (sound five960) (join (sound five964) (sound five968))) (join (sound five972) (join (sound five976) (sound five980)))) (join (join (sound five984) (join (sound five988) (sound five992))) (join (sound five996) (join (sound five1000) (sound five1004))))) (join (join (join (sound five1008) (join (sound five1012) (sound five1016))) (join (sound five1020) (join (sound five1024) (sound five1028)))) (join (join (sound five1032) (join (sound five1036) (sound five1040))) (join (sound five1044) (join (sound five1048) (sound five1052))))))
end TuranK4Minus.ShapeChecks7.B10
