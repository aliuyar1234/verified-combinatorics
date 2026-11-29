import CaccettaHaggkvist.FlagCheckDefs

namespace CaccettaHaggkvist.FlagCertificate
open Density
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem checked26_0 : check5 .b .b .b .z .z = true := by rfl
theorem checked26_1 : check5 .b .b .b .z .f = true := by rfl
theorem checked26_2 : check5 .b .b .b .z .b = true := by rfl
theorem checked26_3 : check5 .b .b .b .f .z = true := by rfl
theorem checked26_4 : check5 .b .b .b .f .f = true := by rfl
theorem checked26_5 : check5 .b .b .b .f .b = true := by rfl
theorem checked26_6 : check5 .b .b .b .b .z = true := by rfl
theorem checked26_7 : check5 .b .b .b .b .f = true := by rfl
theorem checked26_8 : check5 .b .b .b .b .b = true := by rfl
theorem checked26 (x y : E) : check5 .b .b .b x y = true := by
  cases x <;> cases y
  · exact checked26_0
  · exact checked26_1
  · exact checked26_2
  · exact checked26_3
  · exact checked26_4
  · exact checked26_5
  · exact checked26_6
  · exact checked26_7
  · exact checked26_8
end CaccettaHaggkvist.FlagCertificate
