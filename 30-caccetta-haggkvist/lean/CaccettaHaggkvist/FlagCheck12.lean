import CaccettaHaggkvist.FlagCheckDefs

namespace CaccettaHaggkvist.FlagCertificate
open Density
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem checked12_0 : check5 .f .f .z .z .z = true := by rfl
theorem checked12_1 : check5 .f .f .z .z .f = true := by rfl
theorem checked12_2 : check5 .f .f .z .z .b = true := by rfl
theorem checked12_3 : check5 .f .f .z .f .z = true := by rfl
theorem checked12_4 : check5 .f .f .z .f .f = true := by rfl
theorem checked12_5 : check5 .f .f .z .f .b = true := by rfl
theorem checked12_6 : check5 .f .f .z .b .z = true := by rfl
theorem checked12_7 : check5 .f .f .z .b .f = true := by rfl
theorem checked12_8 : check5 .f .f .z .b .b = true := by rfl
theorem checked12 (x y : E) : check5 .f .f .z x y = true := by
  cases x <;> cases y
  · exact checked12_0
  · exact checked12_1
  · exact checked12_2
  · exact checked12_3
  · exact checked12_4
  · exact checked12_5
  · exact checked12_6
  · exact checked12_7
  · exact checked12_8
end CaccettaHaggkvist.FlagCertificate
