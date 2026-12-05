import Folkman.Record.Data.Group2496
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
recordNumerals "../certificates/triangular652/Group2624.bin" 51410 10
noncomputable def subtotal2624 (g : Nat) : Int := (if g < 5 then (if g < 2 then (if g < 1 then number51410 else number51411) else (if g < 3 then number51412 else (if g < 4 then number51413 else number51414))) else (if g < 7 then (if g < 6 then number51415 else number51416) else (if g < 8 then number51417 else (if g < 9 then number51418 else number51419))))
theorem piece2624 (g : Fin 10) : piece g.val 2624 64=subtotal2624 g.val := by decide +kernel +revert
end Folkman.Solution.RoundTwo.Record
