import TuranK4Minus.FastFive
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B49
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five4704 : run (FastFive.check .five) 4704 4 = true := by decide +kernel
private theorem five4708 : run (FastFive.check .five) 4708 4 = true := by decide +kernel
private theorem five4712 : run (FastFive.check .five) 4712 4 = true := by decide +kernel
private theorem five4716 : run (FastFive.check .five) 4716 4 = true := by decide +kernel
private theorem five4720 : run (FastFive.check .five) 4720 4 = true := by decide +kernel
private theorem five4724 : run (FastFive.check .five) 4724 4 = true := by decide +kernel
private theorem five4728 : run (FastFive.check .five) 4728 4 = true := by decide +kernel
private theorem five4732 : run (FastFive.check .five) 4732 4 = true := by decide +kernel
private theorem five4736 : run (FastFive.check .five) 4736 4 = true := by decide +kernel
private theorem five4740 : run (FastFive.check .five) 4740 4 = true := by decide +kernel
private theorem five4744 : run (FastFive.check .five) 4744 4 = true := by decide +kernel
private theorem five4748 : run (FastFive.check .five) 4748 4 = true := by decide +kernel
private theorem five4752 : run (FastFive.check .five) 4752 4 = true := by decide +kernel
private theorem five4756 : run (FastFive.check .five) 4756 4 = true := by decide +kernel
private theorem five4760 : run (FastFive.check .five) 4760 4 = true := by decide +kernel
private theorem five4764 : run (FastFive.check .five) 4764 4 = true := by decide +kernel
private theorem five4768 : run (FastFive.check .five) 4768 4 = true := by decide +kernel
private theorem five4772 : run (FastFive.check .five) 4772 4 = true := by decide +kernel
private theorem five4776 : run (FastFive.check .five) 4776 4 = true := by decide +kernel
private theorem five4780 : run (FastFive.check .five) 4780 4 = true := by decide +kernel
private theorem five4784 : run (FastFive.check .five) 4784 4 = true := by decide +kernel
private theorem five4788 : run (FastFive.check .five) 4788 4 = true := by decide +kernel
private theorem five4792 : run (FastFive.check .five) 4792 4 = true := by decide +kernel
private theorem five4796 : run (FastFive.check .five) 4796 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 4704 4800 := by
  intro i lo hi
  rw [← FastFive.check_eq]
  exact ((join (join (join (join (sound five4704) (join (sound five4708) (sound five4712))) (join (sound five4716) (join (sound five4720) (sound five4724)))) (join (join (sound five4728) (join (sound five4732) (sound five4736))) (join (sound five4740) (join (sound five4744) (sound five4748))))) (join (join (join (sound five4752) (join (sound five4756) (sound five4760))) (join (sound five4764) (join (sound five4768) (sound five4772)))) (join (join (sound five4776) (join (sound five4780) (sound five4784))) (join (sound five4788) (join (sound five4792) (sound five4796)))))) : Span (FastFive.check .five) 4704 4800) i lo hi
end TuranK4Minus.ShapeChecks7.B49
