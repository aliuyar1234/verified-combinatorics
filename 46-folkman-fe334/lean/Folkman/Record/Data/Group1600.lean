import Folkman.Record.Data.Group1472
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
recordNumerals "../certificates/triangular652/Group1600.bin" 51250 10
noncomputable def subtotal1600 (g : Nat) : Int := (if g < 5 then (if g < 2 then (if g < 1 then number51250 else number51251) else (if g < 3 then number51252 else (if g < 4 then number51253 else number51254))) else (if g < 7 then (if g < 6 then number51255 else number51256) else (if g < 8 then number51257 else (if g < 9 then number51258 else number51259))))
theorem piece1600 (g : Fin 10) : piece g.val 1600 64=subtotal1600 g.val := by decide +kernel +revert
end Folkman.Solution.RoundTwo.Record
