import Folkman.Record.Data.Group1024
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
recordNumerals "../certificates/triangular652/Group1152.bin" 51180 10
noncomputable def subtotal1152 (g : Nat) : Int := (if g < 5 then (if g < 2 then (if g < 1 then number51180 else number51181) else (if g < 3 then number51182 else (if g < 4 then number51183 else number51184))) else (if g < 7 then (if g < 6 then number51185 else number51186) else (if g < 8 then number51187 else (if g < 9 then number51188 else number51189))))
theorem piece1152 (g : Fin 10) : piece g.val 1152 64=subtotal1152 g.val := by decide +kernel +revert
end Folkman.Solution.RoundTwo.Record
