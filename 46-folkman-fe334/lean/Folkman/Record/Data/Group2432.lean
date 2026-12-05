import Folkman.Record.Data.Group2304
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
recordNumerals "../certificates/triangular652/Group2432.bin" 51380 10
noncomputable def subtotal2432 (g : Nat) : Int := (if g < 5 then (if g < 2 then (if g < 1 then number51380 else number51381) else (if g < 3 then number51382 else (if g < 4 then number51383 else number51384))) else (if g < 7 then (if g < 6 then number51385 else number51386) else (if g < 8 then number51387 else (if g < 9 then number51388 else number51389))))
theorem piece2432 (g : Fin 10) : piece g.val 2432 64=subtotal2432 g.val := by decide +kernel +revert
end Folkman.Solution.RoundTwo.Record
