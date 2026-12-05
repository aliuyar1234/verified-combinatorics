import Folkman.Record.Data.Group1344
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
recordNumerals "../certificates/triangular652/Group1472.bin" 51230 10
noncomputable def subtotal1472 (g : Nat) : Int := (if g < 5 then (if g < 2 then (if g < 1 then number51230 else number51231) else (if g < 3 then number51232 else (if g < 4 then number51233 else number51234))) else (if g < 7 then (if g < 6 then number51235 else number51236) else (if g < 8 then number51237 else (if g < 9 then number51238 else number51239))))
theorem piece1472 (g : Fin 10) : piece g.val 1472 64=subtotal1472 g.val := by decide +kernel +revert
end Folkman.Solution.RoundTwo.Record
