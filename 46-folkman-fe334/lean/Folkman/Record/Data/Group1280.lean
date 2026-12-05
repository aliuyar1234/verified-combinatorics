import Folkman.Record.Data.Group1152
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
recordNumerals "../certificates/triangular652/Group1280.bin" 51200 10
noncomputable def subtotal1280 (g : Nat) : Int := (if g < 5 then (if g < 2 then (if g < 1 then number51200 else number51201) else (if g < 3 then number51202 else (if g < 4 then number51203 else number51204))) else (if g < 7 then (if g < 6 then number51205 else number51206) else (if g < 8 then number51207 else (if g < 9 then number51208 else number51209))))
theorem piece1280 (g : Fin 10) : piece g.val 1280 64=subtotal1280 g.val := by decide +kernel +revert
end Folkman.Solution.RoundTwo.Record
