import TuranK4Minus.FastFive
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B40
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five3840 : run (FastFive.check .five) 3840 4 = true := by decide +kernel
private theorem five3844 : run (FastFive.check .five) 3844 4 = true := by decide +kernel
private theorem five3848 : run (FastFive.check .five) 3848 4 = true := by decide +kernel
private theorem five3852 : run (FastFive.check .five) 3852 4 = true := by decide +kernel
private theorem five3856 : run (FastFive.check .five) 3856 4 = true := by decide +kernel
private theorem five3860 : run (FastFive.check .five) 3860 4 = true := by decide +kernel
private theorem five3864 : run (FastFive.check .five) 3864 4 = true := by decide +kernel
private theorem five3868 : run (FastFive.check .five) 3868 4 = true := by decide +kernel
private theorem five3872 : run (FastFive.check .five) 3872 4 = true := by decide +kernel
private theorem five3876 : run (FastFive.check .five) 3876 4 = true := by decide +kernel
private theorem five3880 : run (FastFive.check .five) 3880 4 = true := by decide +kernel
private theorem five3884 : run (FastFive.check .five) 3884 4 = true := by decide +kernel
private theorem five3888 : run (FastFive.check .five) 3888 4 = true := by decide +kernel
private theorem five3892 : run (FastFive.check .five) 3892 4 = true := by decide +kernel
private theorem five3896 : run (FastFive.check .five) 3896 4 = true := by decide +kernel
private theorem five3900 : run (FastFive.check .five) 3900 4 = true := by decide +kernel
private theorem five3904 : run (FastFive.check .five) 3904 4 = true := by decide +kernel
private theorem five3908 : run (FastFive.check .five) 3908 4 = true := by decide +kernel
private theorem five3912 : run (FastFive.check .five) 3912 4 = true := by decide +kernel
private theorem five3916 : run (FastFive.check .five) 3916 4 = true := by decide +kernel
private theorem five3920 : run (FastFive.check .five) 3920 4 = true := by decide +kernel
private theorem five3924 : run (FastFive.check .five) 3924 4 = true := by decide +kernel
private theorem five3928 : run (FastFive.check .five) 3928 4 = true := by decide +kernel
private theorem five3932 : run (FastFive.check .five) 3932 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 3840 3936 := by
  intro i lo hi
  rw [← FastFive.check_eq]
  exact ((join (join (join (join (sound five3840) (join (sound five3844) (sound five3848))) (join (sound five3852) (join (sound five3856) (sound five3860)))) (join (join (sound five3864) (join (sound five3868) (sound five3872))) (join (sound five3876) (join (sound five3880) (sound five3884))))) (join (join (join (sound five3888) (join (sound five3892) (sound five3896))) (join (sound five3900) (join (sound five3904) (sound five3908)))) (join (join (sound five3912) (join (sound five3916) (sound five3920))) (join (sound five3924) (join (sound five3928) (sound five3932)))))) : Span (FastFive.check .five) 3840 3936) i lo hi
end TuranK4Minus.ShapeChecks7.B40
