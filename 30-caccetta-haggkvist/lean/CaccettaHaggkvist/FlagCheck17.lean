import CaccettaHaggkvist.FlagCheckDefs

namespace CaccettaHaggkvist.FlagCertificate
open Density
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem checked17_0 : check5 .f .b .b .z .z = true := by rfl
theorem checked17_1 : check5 .f .b .b .z .f = true := by rfl
theorem checked17_2 : check5 .f .b .b .z .b = true := by rfl
theorem checked17_3 : check5 .f .b .b .f .z = true := by rfl
theorem checked17_4 : check5 .f .b .b .f .f = true := by rfl
theorem checked17_5 : check5 .f .b .b .f .b = true := by rfl
theorem checked17_6 : check5 .f .b .b .b .z = true := by rfl
theorem checked17_7 : check5 .f .b .b .b .f = true := by rfl
theorem checked17_8 : check5 .f .b .b .b .b = true := by rfl
theorem checked17 (x y : E) : check5 .f .b .b x y = true := by
  cases x <;> cases y
  · exact checked17_0
  · exact checked17_1
  · exact checked17_2
  · exact checked17_3
  · exact checked17_4
  · exact checked17_5
  · exact checked17_6
  · exact checked17_7
  · exact checked17_8
end CaccettaHaggkvist.FlagCertificate
