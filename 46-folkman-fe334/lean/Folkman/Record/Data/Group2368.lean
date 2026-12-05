import Folkman.Record.Data.Group2240
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
recordNumerals "../certificates/triangular652/Group2368.bin" 51370 10
noncomputable def subtotal2368 (g : Nat) : Int := (if g < 5 then (if g < 2 then (if g < 1 then number51370 else number51371) else (if g < 3 then number51372 else (if g < 4 then number51373 else number51374))) else (if g < 7 then (if g < 6 then number51375 else number51376) else (if g < 8 then number51377 else (if g < 9 then number51378 else number51379))))
theorem piece2368 (g : Fin 10) : piece g.val 2368 64=subtotal2368 g.val := by decide +kernel +revert
end Folkman.Solution.RoundTwo.Record
