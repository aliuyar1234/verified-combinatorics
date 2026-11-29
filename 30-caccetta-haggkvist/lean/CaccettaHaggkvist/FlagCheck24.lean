import CaccettaHaggkvist.FlagCheckDefs

namespace CaccettaHaggkvist.FlagCertificate
open Density
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem checked24_0 : check5 .b .b .z .z .z = true := by rfl
theorem checked24_1 : check5 .b .b .z .z .f = true := by rfl
theorem checked24_2 : check5 .b .b .z .z .b = true := by rfl
theorem checked24_3 : check5 .b .b .z .f .z = true := by rfl
theorem checked24_4 : check5 .b .b .z .f .f = true := by rfl
theorem checked24_5 : check5 .b .b .z .f .b = true := by rfl
theorem checked24_6 : check5 .b .b .z .b .z = true := by rfl
theorem checked24_7 : check5 .b .b .z .b .f = true := by rfl
theorem checked24_8 : check5 .b .b .z .b .b = true := by rfl
theorem checked24 (x y : E) : check5 .b .b .z x y = true := by
  cases x <;> cases y
  · exact checked24_0
  · exact checked24_1
  · exact checked24_2
  · exact checked24_3
  · exact checked24_4
  · exact checked24_5
  · exact checked24_6
  · exact checked24_7
  · exact checked24_8
end CaccettaHaggkvist.FlagCertificate
