import Folkman.Record.Data.Group1088
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
recordNumerals "../certificates/triangular652/Group1216.bin" 51190 10
noncomputable def subtotal1216 (g : Nat) : Int := (if g < 5 then (if g < 2 then (if g < 1 then number51190 else number51191) else (if g < 3 then number51192 else (if g < 4 then number51193 else number51194))) else (if g < 7 then (if g < 6 then number51195 else number51196) else (if g < 8 then number51197 else (if g < 9 then number51198 else number51199))))
theorem piece1216 (g : Fin 10) : piece g.val 1216 64=subtotal1216 g.val := by decide +kernel +revert
end Folkman.Solution.RoundTwo.Record
