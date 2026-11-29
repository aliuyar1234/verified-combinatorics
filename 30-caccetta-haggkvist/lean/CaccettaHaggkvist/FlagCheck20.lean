import CaccettaHaggkvist.FlagCheckDefs

namespace CaccettaHaggkvist.FlagCertificate
open Density
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem checked20_0 : check5 .b .z .b .z .z = true := by rfl
theorem checked20_1 : check5 .b .z .b .z .f = true := by rfl
theorem checked20_2 : check5 .b .z .b .z .b = true := by rfl
theorem checked20_3 : check5 .b .z .b .f .z = true := by rfl
theorem checked20_4 : check5 .b .z .b .f .f = true := by rfl
theorem checked20_5 : check5 .b .z .b .f .b = true := by rfl
theorem checked20_6 : check5 .b .z .b .b .z = true := by rfl
theorem checked20_7 : check5 .b .z .b .b .f = true := by rfl
theorem checked20_8 : check5 .b .z .b .b .b = true := by rfl
theorem checked20 (x y : E) : check5 .b .z .b x y = true := by
  cases x <;> cases y
  · exact checked20_0
  · exact checked20_1
  · exact checked20_2
  · exact checked20_3
  · exact checked20_4
  · exact checked20_5
  · exact checked20_6
  · exact checked20_7
  · exact checked20_8
end CaccettaHaggkvist.FlagCertificate
