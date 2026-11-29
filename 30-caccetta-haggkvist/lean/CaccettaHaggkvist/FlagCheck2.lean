import CaccettaHaggkvist.FlagCheckDefs

namespace CaccettaHaggkvist.FlagCertificate
open Density
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem checked2_0 : check5 .z .z .b .z .z = true := by rfl
theorem checked2_1 : check5 .z .z .b .z .f = true := by rfl
theorem checked2_2 : check5 .z .z .b .z .b = true := by rfl
theorem checked2_3 : check5 .z .z .b .f .z = true := by rfl
theorem checked2_4 : check5 .z .z .b .f .f = true := by rfl
theorem checked2_5 : check5 .z .z .b .f .b = true := by rfl
theorem checked2_6 : check5 .z .z .b .b .z = true := by rfl
theorem checked2_7 : check5 .z .z .b .b .f = true := by rfl
theorem checked2_8 : check5 .z .z .b .b .b = true := by rfl
theorem checked2 (x y : E) : check5 .z .z .b x y = true := by
  cases x <;> cases y
  · exact checked2_0
  · exact checked2_1
  · exact checked2_2
  · exact checked2_3
  · exact checked2_4
  · exact checked2_5
  · exact checked2_6
  · exact checked2_7
  · exact checked2_8
end CaccettaHaggkvist.FlagCertificate
