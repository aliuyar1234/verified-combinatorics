import TuranK4Minus.FastFive
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B39
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five3744 : run (FastFive.check .five) 3744 4 = true := by decide +kernel
private theorem five3748 : run (FastFive.check .five) 3748 4 = true := by decide +kernel
private theorem five3752 : run (FastFive.check .five) 3752 4 = true := by decide +kernel
private theorem five3756 : run (FastFive.check .five) 3756 4 = true := by decide +kernel
private theorem five3760 : run (FastFive.check .five) 3760 4 = true := by decide +kernel
private theorem five3764 : run (FastFive.check .five) 3764 4 = true := by decide +kernel
private theorem five3768 : run (FastFive.check .five) 3768 4 = true := by decide +kernel
private theorem five3772 : run (FastFive.check .five) 3772 4 = true := by decide +kernel
private theorem five3776 : run (FastFive.check .five) 3776 4 = true := by decide +kernel
private theorem five3780 : run (FastFive.check .five) 3780 4 = true := by decide +kernel
private theorem five3784 : run (FastFive.check .five) 3784 4 = true := by decide +kernel
private theorem five3788 : run (FastFive.check .five) 3788 4 = true := by decide +kernel
private theorem five3792 : run (FastFive.check .five) 3792 4 = true := by decide +kernel
private theorem five3796 : run (FastFive.check .five) 3796 4 = true := by decide +kernel
private theorem five3800 : run (FastFive.check .five) 3800 4 = true := by decide +kernel
private theorem five3804 : run (FastFive.check .five) 3804 4 = true := by decide +kernel
private theorem five3808 : run (FastFive.check .five) 3808 4 = true := by decide +kernel
private theorem five3812 : run (FastFive.check .five) 3812 4 = true := by decide +kernel
private theorem five3816 : run (FastFive.check .five) 3816 4 = true := by decide +kernel
private theorem five3820 : run (FastFive.check .five) 3820 4 = true := by decide +kernel
private theorem five3824 : run (FastFive.check .five) 3824 4 = true := by decide +kernel
private theorem five3828 : run (FastFive.check .five) 3828 4 = true := by decide +kernel
private theorem five3832 : run (FastFive.check .five) 3832 4 = true := by decide +kernel
private theorem five3836 : run (FastFive.check .five) 3836 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 3744 3840 := by
  intro i lo hi
  rw [← FastFive.check_eq]
  exact ((join (join (join (join (sound five3744) (join (sound five3748) (sound five3752))) (join (sound five3756) (join (sound five3760) (sound five3764)))) (join (join (sound five3768) (join (sound five3772) (sound five3776))) (join (sound five3780) (join (sound five3784) (sound five3788))))) (join (join (join (sound five3792) (join (sound five3796) (sound five3800))) (join (sound five3804) (join (sound five3808) (sound five3812)))) (join (join (sound five3816) (join (sound five3820) (sound five3824))) (join (sound five3828) (join (sound five3832) (sound five3836)))))) : Span (FastFive.check .five) 3744 3840) i lo hi
end TuranK4Minus.ShapeChecks7.B39
