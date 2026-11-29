import TuranK4Minus.ShapeKernel
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B8
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem three768 : run (fastShapeOK .three) 768 4 = true := by decide +kernel
private theorem three772 : run (fastShapeOK .three) 772 4 = true := by decide +kernel
private theorem three776 : run (fastShapeOK .three) 776 4 = true := by decide +kernel
private theorem three780 : run (fastShapeOK .three) 780 4 = true := by decide +kernel
private theorem three784 : run (fastShapeOK .three) 784 4 = true := by decide +kernel
private theorem three788 : run (fastShapeOK .three) 788 4 = true := by decide +kernel
private theorem three792 : run (fastShapeOK .three) 792 4 = true := by decide +kernel
private theorem three796 : run (fastShapeOK .three) 796 4 = true := by decide +kernel
private theorem three800 : run (fastShapeOK .three) 800 4 = true := by decide +kernel
private theorem three804 : run (fastShapeOK .three) 804 4 = true := by decide +kernel
private theorem three808 : run (fastShapeOK .three) 808 4 = true := by decide +kernel
private theorem three812 : run (fastShapeOK .three) 812 4 = true := by decide +kernel
private theorem three816 : run (fastShapeOK .three) 816 4 = true := by decide +kernel
private theorem three820 : run (fastShapeOK .three) 820 4 = true := by decide +kernel
private theorem three824 : run (fastShapeOK .three) 824 4 = true := by decide +kernel
private theorem three828 : run (fastShapeOK .three) 828 4 = true := by decide +kernel
private theorem three832 : run (fastShapeOK .three) 832 4 = true := by decide +kernel
private theorem three836 : run (fastShapeOK .three) 836 4 = true := by decide +kernel
private theorem three840 : run (fastShapeOK .three) 840 4 = true := by decide +kernel
private theorem three844 : run (fastShapeOK .three) 844 4 = true := by decide +kernel
private theorem three848 : run (fastShapeOK .three) 848 4 = true := by decide +kernel
private theorem three852 : run (fastShapeOK .three) 852 4 = true := by decide +kernel
private theorem three856 : run (fastShapeOK .three) 856 4 = true := by decide +kernel
private theorem three860 : run (fastShapeOK .three) 860 4 = true := by decide +kernel
theorem three : Span (fastShapeOK .three) 768 864 := (join (join (join (join (sound three768) (join (sound three772) (sound three776))) (join (sound three780) (join (sound three784) (sound three788)))) (join (join (sound three792) (join (sound three796) (sound three800))) (join (sound three804) (join (sound three808) (sound three812))))) (join (join (join (sound three816) (join (sound three820) (sound three824))) (join (sound three828) (join (sound three832) (sound three836)))) (join (join (sound three840) (join (sound three844) (sound three848))) (join (sound three852) (join (sound three856) (sound three860))))))
private theorem five768 : run (fastShapeOK .five) 768 4 = true := by decide +kernel
private theorem five772 : run (fastShapeOK .five) 772 4 = true := by decide +kernel
private theorem five776 : run (fastShapeOK .five) 776 4 = true := by decide +kernel
private theorem five780 : run (fastShapeOK .five) 780 4 = true := by decide +kernel
private theorem five784 : run (fastShapeOK .five) 784 4 = true := by decide +kernel
private theorem five788 : run (fastShapeOK .five) 788 4 = true := by decide +kernel
private theorem five792 : run (fastShapeOK .five) 792 4 = true := by decide +kernel
private theorem five796 : run (fastShapeOK .five) 796 4 = true := by decide +kernel
private theorem five800 : run (fastShapeOK .five) 800 4 = true := by decide +kernel
private theorem five804 : run (fastShapeOK .five) 804 4 = true := by decide +kernel
private theorem five808 : run (fastShapeOK .five) 808 4 = true := by decide +kernel
private theorem five812 : run (fastShapeOK .five) 812 4 = true := by decide +kernel
private theorem five816 : run (fastShapeOK .five) 816 4 = true := by decide +kernel
private theorem five820 : run (fastShapeOK .five) 820 4 = true := by decide +kernel
private theorem five824 : run (fastShapeOK .five) 824 4 = true := by decide +kernel
private theorem five828 : run (fastShapeOK .five) 828 4 = true := by decide +kernel
private theorem five832 : run (fastShapeOK .five) 832 4 = true := by decide +kernel
private theorem five836 : run (fastShapeOK .five) 836 4 = true := by decide +kernel
private theorem five840 : run (fastShapeOK .five) 840 4 = true := by decide +kernel
private theorem five844 : run (fastShapeOK .five) 844 4 = true := by decide +kernel
private theorem five848 : run (fastShapeOK .five) 848 4 = true := by decide +kernel
private theorem five852 : run (fastShapeOK .five) 852 4 = true := by decide +kernel
private theorem five856 : run (fastShapeOK .five) 856 4 = true := by decide +kernel
private theorem five860 : run (fastShapeOK .five) 860 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 768 864 := (join (join (join (join (sound five768) (join (sound five772) (sound five776))) (join (sound five780) (join (sound five784) (sound five788)))) (join (join (sound five792) (join (sound five796) (sound five800))) (join (sound five804) (join (sound five808) (sound five812))))) (join (join (join (sound five816) (join (sound five820) (sound five824))) (join (sound five828) (join (sound five832) (sound five836)))) (join (join (sound five840) (join (sound five844) (sound five848))) (join (sound five852) (join (sound five856) (sound five860))))))
end TuranK4Minus.ShapeChecks7.B8
