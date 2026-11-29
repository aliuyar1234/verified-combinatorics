import CaccettaHaggkvist.FlagCheckDefs

namespace CaccettaHaggkvist.FlagCertificate
open Density
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem checked9_0 : check5 .f .z .z .z .z = true := by rfl
theorem checked9_1 : check5 .f .z .z .z .f = true := by rfl
theorem checked9_2 : check5 .f .z .z .z .b = true := by rfl
theorem checked9_3 : check5 .f .z .z .f .z = true := by rfl
theorem checked9_4 : check5 .f .z .z .f .f = true := by rfl
theorem checked9_5 : check5 .f .z .z .f .b = true := by rfl
theorem checked9_6 : check5 .f .z .z .b .z = true := by rfl
theorem checked9_7 : check5 .f .z .z .b .f = true := by rfl
theorem checked9_8 : check5 .f .z .z .b .b = true := by rfl
theorem checked9 (x y : E) : check5 .f .z .z x y = true := by
  cases x <;> cases y
  · exact checked9_0
  · exact checked9_1
  · exact checked9_2
  · exact checked9_3
  · exact checked9_4
  · exact checked9_5
  · exact checked9_6
  · exact checked9_7
  · exact checked9_8
end CaccettaHaggkvist.FlagCertificate
