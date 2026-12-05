import Folkman.Record.Data.Group2176
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
recordNumerals "../certificates/triangular652/Group2304.bin" 51360 10
noncomputable def subtotal2304 (g : Nat) : Int := (if g < 5 then (if g < 2 then (if g < 1 then number51360 else number51361) else (if g < 3 then number51362 else (if g < 4 then number51363 else number51364))) else (if g < 7 then (if g < 6 then number51365 else number51366) else (if g < 8 then number51367 else (if g < 9 then number51368 else number51369))))
theorem piece2304 (g : Fin 10) : piece g.val 2304 64=subtotal2304 g.val := by decide +kernel +revert
end Folkman.Solution.RoundTwo.Record
