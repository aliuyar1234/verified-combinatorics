import CaccettaHaggkvist.FlagCheckDefs

namespace CaccettaHaggkvist.FlagCertificate
open Density
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem checked18_0 : check5 .b .z .z .z .z = true := by rfl
theorem checked18_1 : check5 .b .z .z .z .f = true := by rfl
theorem checked18_2 : check5 .b .z .z .z .b = true := by rfl
theorem checked18_3 : check5 .b .z .z .f .z = true := by rfl
theorem checked18_4 : check5 .b .z .z .f .f = true := by rfl
theorem checked18_5 : check5 .b .z .z .f .b = true := by rfl
theorem checked18_6 : check5 .b .z .z .b .z = true := by rfl
theorem checked18_7 : check5 .b .z .z .b .f = true := by rfl
theorem checked18_8 : check5 .b .z .z .b .b = true := by rfl
theorem checked18 (x y : E) : check5 .b .z .z x y = true := by
  cases x <;> cases y
  · exact checked18_0
  · exact checked18_1
  · exact checked18_2
  · exact checked18_3
  · exact checked18_4
  · exact checked18_5
  · exact checked18_6
  · exact checked18_7
  · exact checked18_8
end CaccettaHaggkvist.FlagCertificate
