import Folkman.Record.Data.Group2432
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
recordNumerals "../certificates/triangular652/Group2560.bin" 51400 10
noncomputable def subtotal2560 (g : Nat) : Int := (if g < 5 then (if g < 2 then (if g < 1 then number51400 else number51401) else (if g < 3 then number51402 else (if g < 4 then number51403 else number51404))) else (if g < 7 then (if g < 6 then number51405 else number51406) else (if g < 8 then number51407 else (if g < 9 then number51408 else number51409))))
theorem piece2560 (g : Fin 10) : piece g.val 2560 64=subtotal2560 g.val := by decide +kernel +revert
end Folkman.Solution.RoundTwo.Record
