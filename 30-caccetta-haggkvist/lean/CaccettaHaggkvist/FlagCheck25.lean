import CaccettaHaggkvist.FlagCheckDefs

namespace CaccettaHaggkvist.FlagCertificate
open Density
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem checked25_0 : check5 .b .b .f .z .z = true := by rfl
theorem checked25_1 : check5 .b .b .f .z .f = true := by rfl
theorem checked25_2 : check5 .b .b .f .z .b = true := by rfl
theorem checked25_3 : check5 .b .b .f .f .z = true := by rfl
theorem checked25_4 : check5 .b .b .f .f .f = true := by rfl
theorem checked25_5 : check5 .b .b .f .f .b = true := by rfl
theorem checked25_6 : check5 .b .b .f .b .z = true := by rfl
theorem checked25_7 : check5 .b .b .f .b .f = true := by rfl
theorem checked25_8 : check5 .b .b .f .b .b = true := by rfl
theorem checked25 (x y : E) : check5 .b .b .f x y = true := by
  cases x <;> cases y
  · exact checked25_0
  · exact checked25_1
  · exact checked25_2
  · exact checked25_3
  · exact checked25_4
  · exact checked25_5
  · exact checked25_6
  · exact checked25_7
  · exact checked25_8
end CaccettaHaggkvist.FlagCertificate
