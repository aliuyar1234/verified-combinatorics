import Folkman.Record.Data.Group1920
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
recordNumerals "../certificates/triangular652/Group2048.bin" 51320 10
noncomputable def subtotal2048 (g : Nat) : Int := (if g < 5 then (if g < 2 then (if g < 1 then number51320 else number51321) else (if g < 3 then number51322 else (if g < 4 then number51323 else number51324))) else (if g < 7 then (if g < 6 then number51325 else number51326) else (if g < 8 then number51327 else (if g < 9 then number51328 else number51329))))
theorem piece2048 (g : Fin 10) : piece g.val 2048 64=subtotal2048 g.val := by decide +kernel +revert
end Folkman.Solution.RoundTwo.Record
