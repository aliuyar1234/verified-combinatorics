import CaccettaHaggkvist.FlagCheckDefs

namespace CaccettaHaggkvist.FlagCertificate
open Density
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem checked11_0 : check5 .f .z .b .z .z = true := by rfl
theorem checked11_1 : check5 .f .z .b .z .f = true := by rfl
theorem checked11_2 : check5 .f .z .b .z .b = true := by rfl
theorem checked11_3 : check5 .f .z .b .f .z = true := by rfl
theorem checked11_4 : check5 .f .z .b .f .f = true := by rfl
theorem checked11_5 : check5 .f .z .b .f .b = true := by rfl
theorem checked11_6 : check5 .f .z .b .b .z = true := by rfl
theorem checked11_7 : check5 .f .z .b .b .f = true := by rfl
theorem checked11_8 : check5 .f .z .b .b .b = true := by rfl
theorem checked11 (x y : E) : check5 .f .z .b x y = true := by
  cases x <;> cases y
  · exact checked11_0
  · exact checked11_1
  · exact checked11_2
  · exact checked11_3
  · exact checked11_4
  · exact checked11_5
  · exact checked11_6
  · exact checked11_7
  · exact checked11_8
end CaccettaHaggkvist.FlagCertificate
